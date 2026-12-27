import Ricci5.KummerFirstOrderMajorant

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Normalized chart kernels. Their mass and the cost controlling the commutator
are invariant under positive dilations for the chart Haar measure. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open scoped Convolution
open ContinuousLinearMap MeasureTheory.Measure


structure ChartKernel (κ : C2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ κ
  compact : HasCompactSupport κ
  nn : ∀ x, 0 ≤ κ x
  mass : (∫ x, κ x ∂windowHaar) = 1

theorem chartKernel_exists : ∃ κ, ChartKernel κ := by
  obtain ⟨χ,sm,co,_,one⟩ := system_cutoff_exists (p:=(0:C2)) (U:=univ) univ_mem
  let f : C2 → ℝ := fun x => χ x * χ x
  have fs : ContDiff ℝ ∞ f := sm.mul sm
  have fc : HasCompactSupport f := by
    apply HasCompactSupport.intro co.isCompact
    intro x hx
    simp [f,image_eq_zero_of_notMem_tsupport hx]
  have fn (x) : 0 ≤ f x := mul_self_nonneg _
  let m := ∫ x, f x ∂windowHaar
  have mp : 0 < m := integral_pos_of_integrable_nonneg_nonzero fs.continuous
    (fs.continuous.integrable_of_hasCompactSupport fc) fn
    (show f 0 ≠ 0 by simp [f,one.self_of_nhds])
  refine ⟨fun x => m⁻¹ * f x,contDiff_const.mul fs,?_,fun x =>
    mul_nonneg (inv_nonneg.mpr mp.le) (fn x),?_⟩
  · apply HasCompactSupport.intro fc.isCompact
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ mp.ne'

def chartDilate (κ : C2 → ℝ) (t : ℝ) (x : C2) :=
  (t ^ Module.finrank ℝ C2)⁻¹ * κ (t⁻¹ • x)

theorem chartDilate_mass (κ : C2 → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x, chartDilate κ t x ∂windowHaar) = ∫ x, κ x ∂windowHaar := by
  unfold chartDilate
  rw [integral_const_mul,integral_comp_inv_smul_of_nonneg windowHaar κ ht.le,smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero _ ht.ne')]

theorem chartDilate_support {κ : C2 → ℝ} (hc : HasCompactSupport κ)
    {t : ℝ} (ht : 0 < t) :
    tsupport (chartDilate κ t) ⊆ (fun x : C2 => t • x) '' tsupport κ := by
  apply closure_minimal _ (hc.isCompact.image (show Continuous (fun z : C2 => t • z) by fun_prop)).isClosed
  intro x hx
  refine ⟨t⁻¹ • x,subset_tsupport κ ?_,smul_inv_smul₀ ht.ne' x⟩
  exact right_ne_zero_of_mul (show (t ^ Module.finrank ℝ C2)⁻¹ * κ (t⁻¹ • x) ≠ 0 from hx)

theorem ChartKernel.dilate {κ : C2 → ℝ} (h : ChartKernel κ)
    {t : ℝ} (ht : 0 < t) : ChartKernel (chartDilate κ t) := by
  refine ⟨contDiff_const.mul (h.smooth.comp (show ContDiff ℝ ∞ (fun z : C2 => t⁻¹ • z) by fun_prop)),?_,
    fun x => mul_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _)) (h.nn _),
    (chartDilate_mass κ ht).trans h.mass⟩
  exact (h.compact.isCompact.image (show Continuous (fun z : C2 => t • z) by fun_prop)).of_isClosed_subset
    isClosed_closure (chartDilate_support h.compact ht)

theorem chartDilate_derivative {κ : C2 → ℝ} (hs : ContDiff ℝ ∞ κ) (t : ℝ) (x : C2) :
    fderiv ℝ (chartDilate κ t) x =
      ((t ^ Module.finrank ℝ C2)⁻¹ * t⁻¹) • fderiv ℝ κ (t⁻¹ • x) := by
  let T : C2 →L[ℝ] C2 := t⁻¹ • ContinuousLinearMap.id ℝ C2
  have d := hs.differentiable (by simp) (T x)
  change fderiv ℝ (fun y => (t ^ Module.finrank ℝ C2)⁻¹ * (κ ∘ T) y) x = _
  rw [fderiv_const_mul (d.comp x T.differentiableAt),fderiv_comp x d T.differentiableAt,
    T.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp [T,mul_assoc]

theorem chartDilate_cost {κ : C2 → ℝ} (hs : ContDiff ℝ ∞ κ)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, jetKernelCost (chartDilate κ t) x ∂windowHaar) =
      ∫ x, jetKernelCost κ x ∂windowHaar := by
  have e : jetKernelCost (chartDilate κ t) = chartDilate (jetKernelCost κ) t := by
    funext x
    unfold jetKernelCost
    rw [chartDilate_derivative hs,norm_smul]
    simp only [chartDilate,norm_smul,Real.norm_eq_abs,abs_mul,abs_inv,abs_pow,abs_of_pos ht]
    ring
  rw [e,chartDilate_mass _ ht]

end Ricci5.Kummer.Forms.IndependentMarking
