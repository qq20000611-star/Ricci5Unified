import Ricci5.KummerOrbitExceptionalInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}

open QuatCalc

theorem chart_cauchy {f g : C2 → ℝ} (hf : MemLp f 2 windowHaar) (hg : MemLp g 2 windowHaar) :
    (∫ x, f x * g x ∂windowHaar)^2 ≤
      (∫ x, f x ^ 2 ∂windowHaar) * ∫ x, g x ^ 2 ∂windowHaar := by
  rw [←chart_inner_integral hf hg,←sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans
  rw [mul_pow,chartNorm_sq hf,chartNorm_sq hg]

theorem smooth_distribution_bd {F : C2 → Two} (sm : ContDiff ℝ ∞ F)
    {S : Set C2} (hk : IsCompact S) {φ : C2 → ℝ} (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (sub : tsupport φ ⊆ S) (L : Two →L[ℝ] ℝ) (v : C2) :
    (∫ x, L (F x) * fderiv ℝ φ x v ∂windowHaar)^2 ≤
      (‖L‖^2 * ∫ x in S, ‖fderiv ℝ F x v‖^2 ∂windowHaar) *
      ∫ x, φ x ^ 2 ∂windowHaar := by
  let f := L ∘ F
  have cf : ContDiff ℝ ∞ f := L.contDiff.comp sm
  have dc : Continuous (fun x => fderiv ℝ f x v) :=
    (cf.continuous_fderiv (by simp)).clm_apply continuous_const
  have dp : Continuous (fun x => fderiv ℝ φ x v) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have ip := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=windowHaar) (f:=f)
    (g:=φ) (v:=v) ((dc.mul hs.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((cf.continuous.mul dp).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left)
    ((cf.continuous.mul hs.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => cf.differentiable (by simp) x) (fun x _ => hs.differentiable (by simp) x)
  let g := S.indicator (fun x => fderiv ℝ f x v)
  have mg : MemLp g 2 windowHaar := (memLp_indicator_iff_restrict hk.measurableSet).mpr
    (compact_chart_memLp hk dc.continuousOn 2)
  have e : (fun x => fderiv ℝ f x v * φ x) = fun x => g x * φ x := by
    funext x
    by_cases hx : x ∈ S
    · simp [g,hx]
    · simp [show φ x = 0 from (notMem_tsupport_iff_eventuallyEq.mp (mt (@sub x) hx)).eq_of_nhds]
  change (∫ x, f x * fderiv ℝ φ x v ∂windowHaar)^2 ≤ _
  rw [ip,neg_sq,e]
  apply (chart_cauchy mg (hs.continuous.memLp_of_hasCompactSupport hc)).trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=S) (fun x hx => by
    simp [g,show x ∉ S from hx]),←integral_const_mul]
  have cm : Continuous (fun x => fderiv ℝ F x v) :=
    (sm.continuous_fderiv (by simp)).clm_apply continuous_const
  have ig : Integrable (fun x => g x ^ 2) windowHaar := by
    simp only [sq]; exact mg.integrable_mul mg
  apply setIntegral_mono_on ig.restrict
    (((cm.norm.pow 2).continuousOn.integrableOn_compact hk).const_mul _) hk.measurableSet
  intro x hx
  simp only [g,indicator_of_mem hx,f,fderiv_comp x L.differentiableAt
    (sm.differentiable (by simp) x),L.fderiv,ContinuousLinearMap.comp_apply,Pi.pow_apply]
  rw [←sq_abs,←Real.norm_eq_abs,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2


theorem WeakModeSystem.distribution_estimate {o : C2} {r ρ : ℝ} {B : C2 → ChartTriple}
    {Γ : C2 → Connection} {Ω : Tip → C2 → Two}
    (sys : WeakModeSystem (closedBall o ρ) B Γ Ω) (hr : 0 < r) (lt : r < ρ)
    (b : Tip) (L : Two →L[ℝ] ℝ) :
    let f := fun x => L ((closedBall o ρ).indicator (Ω b) x)
    MemLp f 2 windowHaar ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ v : C2, ‖v‖ ≤ 1 →
      ∀ φ : C2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ closedBall o r →
      (∫ x, f x * fderiv ℝ φ x v ∂windowHaar)^2 ≤ C * ∫ x, φ x ^ 2 ∂windowHaar := by
  intro f
  let w := (closedBall o ρ).indicator (Ω b)
  have mw : MemLp w 2 windowHaar :=
    (memLp_indicator_iff_restrict (f:=Ω b) sys.compact.measurableSet).mpr (sys.closed b).1
  let _ : IsFiniteMeasure (windowHaar.restrict (closedBall o ρ)) :=
    ⟨by simpa using sys.compact.measure_lt_top (μ:=windowHaar)⟩
  have wi : Integrable w windowHaar :=
    (integrable_indicator_iff (f:=Ω b) (μ:=windowHaar) sys.compact.measurableSet).mpr
      ((sys.closed b).1.integrable (by norm_num))
  obtain ⟨κ,hk⟩ := chartKernel_exists
  obtain ⟨C,cp,bd⟩ := sys.interior_bound hr (show r < (r+ρ)/2 by linarith) (by linarith) hk
  let E := ∫ x in closedBall o ρ, ‖Ω b x‖^2 ∂windowHaar
  have ep : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  refine ⟨L.lipschitzWith.comp_memLp (map_zero L) mw,‖L‖^2 * (C*E),by positivity,?_⟩
  intro v hv φ hs hc sub
  have lim := chart_pair_tendsto (L.integrable_comp wi) hk
    ((hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=v)))
    (hc.fderiv_apply ℝ v)
  apply le_of_tendsto (lim.pow 2)
  filter_upwards [bd,self_mem_nhdsWithin] with t ht tp
  have kt := hk.dilate (show 0 < t from tp)
  have e := smooth_distribution_bd (ht b).1 (isCompact_closedBall o r) hs hc sub L v
  rw [←smoothTwo_component wi kt.smooth kt.compact L]
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((ht b).2.2 v hv) (sq_nonneg _))
    (integral_nonneg fun _ => sq_nonneg _))

end Ricci5.Kummer.Forms.IndependentMarking
