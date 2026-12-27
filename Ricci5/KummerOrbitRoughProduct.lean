import Ricci5.KummerOrbitCoupledFamilyOrder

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
open Metric


theorem chart_mollify_uniform {a κ : C2 → ℝ} (ca : Continuous a)
    (sa : HasCompactSupport a) (hk : ChartKernel κ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, |chartMollify a (chartDilate κ t) x - a x| ≤ ε := by
  obtain ⟨δ,hd,uc⟩ := Metric.uniformContinuous_iff.mp (sa.uniformContinuous_of_continuous ca) _ he
  filter_upwards [hk.shrink hd,self_mem_nhdsWithin] with t ht tp
  intro x
  let k := chartDilate κ t
  have kt := hk.dilate (show 0 < t from tp)
  have ki := (kt.smooth.continuous.integrable_of_hasCompactSupport (μ:=windowHaar) kt.compact).comp_sub_left x
  have ai := chartMollify_int (ca.locallyIntegrable (μ:=windowHaar)) kt.smooth.continuous kt.compact x
  have eq (b : ℝ) : (∫ y, b*k (x-y) ∂windowHaar) = b := by
    rw [integral_const_mul,integral_sub_left_eq_self,show (∫ y, k y ∂windowHaar) = 1 from kt.mass,mul_one]
  rw [chartMollify_eval,←eq (a x),←integral_sub ai (ki.const_mul _),←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ (eq ε).le
  apply integral_mono (ai.sub (ki.const_mul _)).norm (ki.const_mul _)
  intro y
  dsimp only [Pi.sub_apply]
  change ‖a y * k (x-y) - a x * k (x-y)‖ ≤ _
  rw [←sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (kt.nn _)]
  by_cases hy : x-y ∈ tsupport k
  · apply mul_le_mul_of_nonneg_right _ (kt.nn _)
    rw [←Real.dist_eq,dist_comm]
    exact (uc (by rw [dist_eq_norm];exact ht _ hy)).le
  · have z : chartDilate κ t (x-y) = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [z]

theorem chart_cont_pair {a κ g : C2 → ℝ} (ca : Continuous a)
    (sa : HasCompactSupport a) (hk : ChartKernel κ) (gi : Integrable g windowHaar) :
    Tendsto (fun t => ∫ x, chartMollify a (chartDilate κ t) x * g x ∂windowHaar)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, a x * g x ∂windowHaar)) := by
  let b := ∫ x, |g x| ∂windowHaar
  have bp : 0 ≤ b := integral_nonneg fun _ => abs_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε ep
  let d := ε/(b+1)
  have dp : 0 < d := by unfold d;positivity
  filter_upwards [chart_mollify_uniform ca sa hk dp,self_mem_nhdsWithin] with t ht tp
  have kt := hk.dilate (show 0 < t from tp)
  let A := chartMollify a (chartDilate κ t)
  have ct : Continuous A := kt.compact.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    ca.locallyIntegrable kt.smooth.continuous
  obtain ⟨C,bC⟩ := sa.exists_bound_of_continuous ca
  have ia : Integrable (fun x => a x * g x) windowHaar :=
    gi.bdd_mul ca.aestronglyMeasurable (Eventually.of_forall bC)
  have id : Integrable (fun x => (A x - a x)*g x) windowHaar :=
    gi.bdd_mul (ct.sub ca).aestronglyMeasurable (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (ht x))
  have iA : Integrable (fun x => A x*g x) windowHaar := by
    simpa only [Pi.add_def,sub_mul,sub_add_cancel] using id.add ia
  rw [dist_eq_norm,←integral_sub iA ia]
  simp_rw [←sub_mul]
  apply lt_of_le_of_lt (norm_integral_le_integral_norm _) 
  have h : (∫ x, ‖(A x-a x)*g x‖ ∂windowHaar) ≤ ∫ x, d*|g x| ∂windowHaar := by
    apply integral_mono id.norm (gi.abs.const_mul d)
    intro x
    dsimp only
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (ht x) (abs_nonneg _)
  apply h.trans_lt
  rw [integral_const_mul]
  exact (mul_lt_mul_of_pos_left (lt_add_one b) dp).trans_eq (div_mul_cancel₀ _ (by positivity))



theorem ChartWeakDerivative.mul_continuous {f g a b : C2 → ℝ} {v : C2}
    (h : ChartWeakDerivative f v g) (d : ChartWeakDerivative a v b)
    (cf : Continuous f) (sf : HasCompactSupport f) (ca : Continuous a) (sa : HasCompactSupport a) :
    ChartWeakDerivative (a*f) v (a*g+b*f) := by
  have ag : MemLp (a*g) 2 windowHaar := (ca.memLp_top_of_hasCompactSupport sa _).mul h.1
  have bf : MemLp (b*f) 2 windowHaar := by
    rw [mul_comm]
    exact (cf.memLp_top_of_hasCompactSupport sf _).mul d.1
  refine ⟨ag.add bf,?_⟩
  intro φ hs hc
  obtain ⟨κ,hk⟩ := chartKernel_exists
  have ai := ca.integrable_of_hasCompactSupport (μ:=windowHaar) sa
  have bi : Integrable b windowHaar := by
    obtain ⟨u,du,sub⟩ := d.support_rep
    exact (chart_compact_int du.1 (sa.isCompact.of_isClosed_subset (isClosed_tsupport _) sub)).congr
      (du.unique_ae d)
  have mp : MemLp φ 2 windowHaar := hs.continuous.memLp_of_hasCompactSupport hc
  let ψ := fun x => fderiv ℝ φ x v
  have cp : Continuous ψ := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have l := chart_pair_tendsto ai hk (cf.mul cp) sf.mul_right
  have r := chart_pair_tendsto bi hk (cf.mul hs.continuous) sf.mul_right
  have t := chart_cont_pair ca sa hk (h.1.integrable_mul mp)
  have eq : (∫ x, a x * (f x * ψ x) ∂windowHaar) + (∫ x, b x * (f x * φ x) ∂windowHaar) =
      -(∫ x, a x * (g x * φ x) ∂windowHaar) := by
    apply tendsto_nhds_unique (l.add r)
    apply t.neg.congr'
    filter_upwards [self_mem_nhdsWithin] with s hp
    have kt := hk.dilate (show 0 < s from hp)
    let A := chartMollify a (chartDilate κ s)
    let B := chartMollify b (chartDilate κ s)
    have sm : ContDiff ℝ ∞ A := kt.compact.contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) ai.locallyIntegrable kt.smooth
    have e (x) : fderiv ℝ A x v = B x :=
      (chartMollify_derivative ai.locallyIntegrable kt.smooth kt.compact x v).trans
        (d.reflected kt.smooth kt.compact x)
    have z := h.2 (A*φ) (sm.mul hs) hc.mul_left
    have ex : (fun x => f x * fderiv ℝ (A * φ) x v) =
        fun x => A x*(f x*ψ x) + B x*(f x*φ x) := by
      funext x
      simp only [ψ,fderiv_mul (sm.differentiable (by simp) x) (hs.differentiable (by simp) x),
        _root_.add_apply,_root_.smul_apply,smul_eq_mul,e]
      ring
    have cb : Continuous B := kt.compact.continuous_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) bi.locallyIntegrable kt.smooth.continuous
    have ix : Integrable (fun x => A x*(f x*ψ x)) windowHaar :=
      (sm.continuous.mul (cf.mul cp)).integrable_of_hasCompactSupport sf.mul_right.mul_left
    have iy : Integrable (fun x => B x*(f x*φ x)) windowHaar :=
      (cb.mul (cf.mul hs.continuous)).integrable_of_hasCompactSupport sf.mul_right.mul_left
    rw [ex,integral_add ix iy] at z
    simp only [Pi.mul_apply,mul_left_comm (g _) (A _)] at z
    exact z.symm
  have ix : Integrable (fun x => a x * g x * φ x) windowHaar := ag.integrable_mul mp
  have iy : Integrable (fun x => b x * f x * φ x) windowHaar := bf.integrable_mul mp
  simp only [Pi.add_apply,Pi.mul_apply,add_mul]
  rw [integral_add ix iy]
  simp only [mul_assoc]
  unfold ψ at eq
  linarith only [eq]

end Ricci5.Kummer.Forms.IndependentMarking
