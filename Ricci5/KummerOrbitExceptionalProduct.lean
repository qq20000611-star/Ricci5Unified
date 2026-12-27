import Ricci5.KummerOrbitExceptionalFirstOrder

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


theorem chart_compact_int {f : C2 → ℝ} (hf : MemLp f 2 windowHaar) (cf : HasCompactSupport f) :
    Integrable f windowHaar :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
    ((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact cf.isCompact)

theorem ChartWeakDerivative.reflected {f g κ : C2 → ℝ} {v : C2}
    (h : ChartWeakDerivative f v g) (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (x : C2) :
    chartMollify f (jetKernelDir κ v) x = chartMollify g κ x := by
  let φ := fun y => κ (x-y)
  have sm : ContDiff ℝ ∞ φ := hs.comp (contDiff_const.sub contDiff_id)
  have cp : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have e := h.2 φ sm cp
  simp only [φ,reflected_kernel_deriv hs,mul_neg,integral_neg,neg_inj] at e
  exact e

theorem ChartWeakDerivative.c1_test {f g φ : C2 → ℝ} {v : C2}
    (h : ChartWeakDerivative f v g) (hf : MemLp f 2 windowHaar) (cf : HasCompactSupport f)
    (hs : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, f x * fderiv ℝ φ x v ∂windowHaar) = -(∫ x, g x * φ x ∂windowHaar) := by
  have fi := chart_compact_int hf cf
  have gi : Integrable g windowHaar := by
    obtain ⟨u,du,sub⟩ := h.support_rep
    exact (chart_compact_int du.1 (cf.isCompact.of_isClosed_subset (isClosed_tsupport _) sub)).congr
      (du.unique_ae h)
  obtain ⟨κ,hk⟩ := chartKernel_exists
  have cd := (hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=v))
  have l := chart_pair_tendsto fi hk cd (hc.fderiv_apply ℝ v)
  have r := (chart_pair_tendsto gi hk hs.continuous hc).neg
  apply tendsto_nhds_unique l
  apply r.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have kt := hk.dilate (show 0 < t from ht)
  let F := chartMollify f (chartDilate κ t)
  have sm : ContDiff ℝ ∞ F := kt.compact.contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) fi.locallyIntegrable kt.smooth
  have e (x) : fderiv ℝ F x v = chartMollify g (chartDilate κ t) x :=
    (chartMollify_derivative fi.locallyIntegrable kt.smooth kt.compact x v).trans
      (h.reflected kt.smooth kt.compact x)
  have ip := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=windowHaar) (f:=F)
    (g:=φ) (v:=v)
    ((((sm.continuous_fderiv (by simp)).clm_apply continuous_const).mul hs.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((sm.continuous.mul cd).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left)
    ((sm.continuous.mul hs.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => sm.differentiable (by simp) x) (fun x _ => hs.differentiable (by simp) x)
  simp_rw [e] at ip
  exact ip.symm
theorem ChartWeakDerivative.mul_c1 {f g a : C2 → ℝ} {v : C2}
    (h : ChartWeakDerivative f v g) (hf : MemLp f 2 windowHaar)
    (cf : HasCompactSupport f) (ha : ContDiff ℝ 1 a) (ca : HasCompactSupport a) :
    ChartWeakDerivative (a * f) v (chartProductDir a f g v) := by
  have ma := ha.continuous.memLp_top_of_hasCompactSupport ca windowHaar
  have da : MemLp (fun x => fderiv ℝ a x v) ⊤ windowHaar :=
    ((ha.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (ca.fderiv_apply ℝ v) windowHaar
  have af : MemLp (a * f) 2 windowHaar := ma.mul hf
  have ag : MemLp (a * g) 2 windowHaar := ma.mul h.1
  have df : MemLp (fun x => fderiv ℝ a x v * f x) 2 windowHaar := da.mul hf
  refine ⟨ag.add df,?_⟩
  intro φ hs hc
  have mp : MemLp φ 2 windowHaar := hs.continuous.memLp_of_hasCompactSupport hc
  have eq := h.c1_test hf cf (φ:=a * φ) (ha.mul (hs.of_le (by simp))) hc.mul_left
  let X (x : C2) := (a * f) x * fderiv ℝ φ x v
  let Y (x : C2) := fderiv ℝ a x v * f x * φ x
  let Z (x : C2) := a x * g x * φ x
  have iX : Integrable X windowHaar := af.integrable_mul (chartDir_L2 hs hc v)
  have iY : Integrable Y windowHaar := df.integrable_mul mp
  have iZ : Integrable Z windowHaar := ag.integrable_mul mp
  have e : (fun x => f x * fderiv ℝ (a * φ) x v) = fun x => X x + Y x := by
    funext x
    simp only [X,Y,Pi.mul_apply,fderiv_mul (ha.differentiable (by simp) x)
      (hs.differentiable (by simp) x),_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  have z : (fun x => g x * (a * φ) x) = Z := by
    funext x
    simp only [Z,Pi.mul_apply]
    ring
  have r : (fun x => chartProductDir a f g v x * φ x) = fun x => Z x + Y x := by
    funext x
    exact add_mul _ _ _
  rw [e,z,integral_add iX iY] at eq
  rw [r,integral_add iZ iY]
  change (∫ x, X x ∂windowHaar) = _
  linarith

theorem ChartOrder.mul_finite {n : ℕ} {f a : C2 → ℝ} (h : ChartOrder n f)
    (cf : HasCompactSupport f) (ha : ContDiff ℝ n a) (ca : HasCompactSupport a) :
    ChartOrder n (a*f) := by
  induction n generalizing f a with
  | zero =>
    rw [ChartOrder]
    exact (ha.continuous.memLp_top_of_hasCompactSupport ca windowHaar).mul h.mem
  | succ n ih =>
    have sm : ContDiff ℝ 1 a := ha.of_le (by norm_cast;omega)
    have low : ContDiff ℝ n a := ha.of_le (by norm_cast;omega)
    rw [ChartOrder] at h ⊢
    refine ⟨ih h.1 cf low ca,?_⟩
    intro i
    obtain ⟨u,du,hu⟩ := h.2 i
    obtain ⟨v,dv,sv⟩ := du.support_rep
    have hv := hu.congr_ae (du.unique_ae dv)
    have cv : HasCompactSupport v := cf.isCompact.of_isClosed_subset (isClosed_tsupport _) sv
    have da : ContDiff ℝ n (jetKernelDir a (tangentBasis i)) :=
      (ha.fderiv_right (m:=n) (by simp)).clm_apply contDiff_const
    exact ⟨_,dv.mul_c1 h.1.mem cf sm ca,
      (ih hv cv low ca).add (ih h.1 cf da (ca.fderiv_apply ℝ _))⟩

theorem ChartWeakDerivative.sum {ι : Type} [Fintype ι] {f g : ι → C2 → ℝ} {v : C2}
    (hf : ∀ i, MemLp (f i) 2 windowHaar) (h : ∀ i, ChartWeakDerivative (f i) v (g i)) :
    ChartWeakDerivative (fun x => ∑ i, f i x) v (fun x => ∑ i, g i x) := by
  classical
  have aux (s : Finset ι) : ChartWeakDerivative (∑ i ∈ s, f i) v (∑ i ∈ s, g i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨MemLp.zero,fun _ _ _ => by simp⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (h i).add ih (hf i) (memLp_finsetSum' _ (fun j _ => hf j))
  simpa only [←Finset.sum_apply] using aux Finset.univ

end Ricci5.Kummer.Forms.IndependentMarking
