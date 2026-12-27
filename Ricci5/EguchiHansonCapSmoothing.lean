import Ricci5.KummerCanonicalForm
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local regularization in the real affine coordinates of the EH cap.
All averages use a fixed compact integration domain, including at radius zero. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped Convolution
namespace Ricci5.Kummer.CapSmoothing
open CanonicalForm

abbrev coordinateMeasure : Measure C2 := Measure.addHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Joint continuity under an integral whose support in the integration
variable is contained in a fixed compact set. -/
theorem continuous_integral_fixed {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyCompactSpace P]
    (f : P → C2 → E) (hf : Continuous f.uncurry) {K : Set C2} (hK : IsCompact K)
    (hz : ∀ p y, y ∉ K → f p y = 0) : Continuous (fun p => ∫ y, f p y ∂coordinateMeasure) := by
  have equal (p : P) : (∫ y in K, f p y ∂coordinateMeasure) = ∫ y, f p y ∂coordinateMeasure :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hz p)
  simpa only [← equal] using (continuous_parametric_integral_of_continuous
    (μ := coordinateMeasure) hf hK)

def average (k : C2 → ℝ) (g : C2 → E) (r : ℝ) (x : C2) : E :=
  ∫ y, k y • g (x - r • y) ∂coordinateMeasure

omit [CompleteSpace E] in
theorem average_continuous {k : C2 → ℝ} (hk : Continuous k) (hs : HasCompactSupport k)
    {g : C2 → E} (hg : Continuous g) :
    Continuous (fun z : ℝ × C2 => average k g z.1 z.2) := by
  apply continuous_integral_fixed (K := tsupport k)
  · change Continuous (fun z : (ℝ × C2) × C2 => k z.2 • g (z.1.2-z.1.1 • z.2))
    fun_prop
  · exact hs
  · intro z y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

theorem average_zero (k : C2 → ℝ) (g : C2 → E) (x : C2) :
    average k g 0 x = (∫ y, k y ∂coordinateMeasure) • g x := by
  simp [average, integral_smul_const]

def bump : ContDiffBump (0 : C2) := ⟨1, 2, by norm_num, by norm_num⟩
def kernel : C2 → ℝ := bump.normed coordinateMeasure

theorem kernel_smooth : ContDiff ℝ (⊤ : ℕ∞) kernel := bump.contDiff_normed
theorem kernel_compact : HasCompactSupport kernel := bump.hasCompactSupport_normed
theorem kernel_mass : (∫ y, kernel y ∂coordinateMeasure) = 1 := bump.integral_normed

theorem average_kernel_zero (g : C2 → E) (x : C2) : average kernel g 0 x = g x := by
  rw [average_zero, kernel_mass, one_smul]

omit [CompleteSpace E] in
theorem average_eq_convolution {r : ℝ} (hr : r ≠ 0) (k : C2 → ℝ) (g : C2 → E) (x : C2) :
    average k g r x = (k ⋆[lsmul ℝ ℝ, coordinateMeasure] (fun z => g (r • z))) (r⁻¹ • x) := by
  simp [average, MeasureTheory.convolution, smul_sub, smul_smul, hr]

omit [CompleteSpace E] in
theorem average_smooth {k : C2 → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hs : HasCompactSupport k) {g : C2 → E} (hg : Continuous g) {r : ℝ} (hr : r ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (average k g r) := by
  have hl : LocallyIntegrable (fun z : C2 => g (r • z)) coordinateMeasure :=
    (show Continuous (fun z : C2 => g (r • z)) by fun_prop).locallyIntegrable
  simp_rw [funext (average_eq_convolution hr k g)]
  exact (hs.contDiff_convolution_left (lsmul ℝ ℝ) hk hl).comp
    (show ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 => r⁻¹ • z) by fun_prop)

/-- Continuous extension of the divided difference of a coefficient,
including when the two endpoints coincide. -/
def slope (a : C2 → ℂ) (r : ℝ) (x y : C2) : ℂ :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ a (x - (t*r) • y) y

theorem slope_continuous {a : C2 → ℂ} (ha : ContDiff ℝ 1 a) :
    Continuous (fun z : (ℝ × C2) × C2 => slope a z.1.1 z.1.2 z.2) := by
  have hh := ha.continuous_fderiv (by norm_num)
  have hc : Continuous (fun v : ((ℝ × C2) × C2) × ℝ =>
      fderiv ℝ a (v.1.1.2 - (v.2*v.1.1.1) • v.1.2) v.1.2) := by fun_prop
  unfold slope
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous (μ := volume) hc isCompact_Icc

theorem sub_eq_smul_slope {a : C2 → ℂ} (ha : ContDiff ℝ 1 a) (r : ℝ) (x y : C2) :
    a x - a (x-r • y) = r • slope a r x y := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => a (x-(t*r) • y))
      ((-r) • fderiv ℝ a (x-(t*r) • y) y) t := by
    have H : HasDerivAt (fun t : ℝ => x-(t*r) • y) ((-r) • y) t := by
      simpa [Pi.sub_def, id_eq, neg_smul] using (hasDerivAt_const t x).sub (((hasDerivAt_id t).mul_const r).smul_const y)
    simpa [Function.comp_def] using (ha.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t H
  have hc := ha.continuous_fderiv (by norm_num)
  have hint : Continuous (fun t : ℝ => (-r) • fderiv ℝ a (x-(t*r) • y) y) := by fun_prop
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hd t) (hint.intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul] at eq
  simp only [neg_smul, zero_mul, zero_smul, sub_zero, one_mul] at eq
  change - (r • slope a r x y) = _ at eq
  rw [← neg_sub] at eq
  exact (neg_inj.mp eq).symm

end Ricci5.Kummer.CapSmoothing
