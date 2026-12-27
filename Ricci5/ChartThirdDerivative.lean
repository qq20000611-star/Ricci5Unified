import Ricci5.DyadicHessianQuotient
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! A uniform spatial Hölder estimate on the translated highest derivative
gains a genuine classical derivative; the moving translations need no
assumed convergence in a Hölder norm. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem dyadicQuot_pointwise {f : E → F} {x : E} {L : E →L[ℝ] F} (df : HasFDerivAt f L x) (v : E) :
    Tendsto (fun n => dyadicQuot f v n x) atTop (𝓝 (L v)) := by
  have path : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    have h := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const v)
    change HasDerivAt (fun t : ℝ => x+t • v) (0+(1:ℝ) • v) 0 at h
    simpa only [one_smul,zero_add] using h
  have dl : HasDerivAt (fun t : ℝ => f (x+t • v)) (L v) 0 := by
    have h : HasFDerivAt f L (x+(0:ℝ) • v) := by simpa using df
    exact h.comp_hasDerivAt _ path
  have tp : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      .of_forall fun n => pow_pos (by norm_num : (0:ℝ)<1/2) n⟩
  simpa [Function.comp_def,dyadicQuot,halfStep,inv_pow] using dl.tendsto_slope_zero_right.comp tp

theorem directional_derivative_of_schauder [CompleteSpace F] {f : E → F} {D : E → E →L[ℝ] F}
    {U K : Set E} (op : IsOpen K) (inside : K⊆U) (v : E)
    (buf : ∀ x∈K, ∀ n, x+halfStep v n∈U) (df : ∀ x∈U, HasFDerivAt f (D x) x)
    {α C : ℝ} (ha : 0<α) (hc : 0≤C)
    (hold : ∀ n, ∀ x∈U, ∀ y∈U, dist (dyadicQuot D v n x) (dyadicQuot D v n y)≤C*dist x y^α) :
    ∃ H : E → E →L[ℝ] F, (∀ x∈K, HasFDerivAt (fun z => D z v) (H x) x) ∧
      ContinuousOn H K ∧ ∀ x∈K, ∀ y∈K, dist (H x) (H y)≤C*dist x y^α := by
  obtain ⟨H,lim,osc⟩ := dyadic_spatial_limit D v inside (fun x hx n => buf x hx (n+1)) ha hc hold
  have dq n x (hx : x∈K) : HasFDerivAt (dyadicQuot f v n) (dyadicQuot D v n x) x := by
    have tr := (hasFDerivAt_comp_add_right (halfStep v n)).mpr (df _ (buf x hx n))
    exact (tr.sub (df x (inside hx))).const_smul _
  have point x (hx : x∈K) := dyadicQuot_pointwise (df x (inside hx)) v
  refine ⟨H,fun x hx => hasFDerivAt_of_tendstoUniformlyOn op lim dq point hx,?_,osc⟩
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  have small : Tendsto (fun t : ℝ => C*t^α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using
      ((Real.continuousAt_rpow_const (0:ℝ) α (Or.inr ha.le)).tendsto.const_mul C)
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp (small.eventually_lt_const he)
  refine ⟨δ,hd,fun y hy hyδ => (osc y hy x hx).trans_lt (hδ ?_)⟩
  simpa using hyδ

theorem third_derivative_of_schauder [FiniteDimensional ℝ E] [CompleteSpace F] {f : E → F}
    {U K : Set E} (ou : IsOpen U) (ok : IsOpen K) (inside : K⊆U) (sm : ContDiffOn ℝ 2 f U)
    {α : ℝ} (ha : 0<α)
    (rows : ∀ v : E, ∃ θ C : ℝ, 0<θ ∧ 0≤C ∧
      (∀ x∈K, ∀ n, x+halfStep (θ • v) n∈U) ∧
      ∀ n, ∀ x∈U, ∀ y∈U, dist (dyadicQuot (fderiv ℝ (fderiv ℝ f)) (θ • v) n x)
        (dyadicQuot (fderiv ℝ (fderiv ℝ f)) (θ • v) n y)≤C*dist x y^α) :
    ContDiffOn ℝ 3 f K := by
  have lower := (contDiffOn_succ_iff_fderiv_of_isOpen (n:=1) ou).mp sm
  have grad := lower.2.2.differentiableOn (by norm_num)
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=2) ok).mpr
  refine ⟨lower.1.mono inside,by simp,?_⟩
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=1) ok).mpr
  refine ⟨grad.mono inside,by simp,contDiffOn_clm_apply.mpr fun v => ?_⟩
  obtain ⟨θ,C,hθ,hC,buf,est⟩ := rows v
  obtain ⟨L,dL,cL,_⟩ := directional_derivative_of_schauder ok inside (θ • v) buf
    (fun x hx => ((grad x hx).differentiableAt (ou.mem_nhds hx)).hasFDerivAt) ha hC est
  have d : ContDiffOn ℝ 1 (fun x => fderiv ℝ (fderiv ℝ f) x (θ • v)) K := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=0) ok).mpr
    refine ⟨fun x hx => (dL x hx).differentiableAt.differentiableWithinAt,by simp,contDiffOn_zero.mpr ?_⟩
    exact cL.congr (fun x hx => (dL x hx).fderiv)
  simpa only [map_smul,inv_smul_smul₀ hθ.ne'] using d.const_smul θ⁻¹

end Ricci5.Analysis
