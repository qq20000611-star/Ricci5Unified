import Ricci5.EguchiHansonCapSmoothingDerivative

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The first derivatives of the commutator of convolution with a variable
coefficient go to zero, even when the differentiated covector component
occurring in the commutator is only continuous. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Ricci5.Kummer.CapSmoothing
open CanonicalForm

theorem kernelDir_moment (A : C2 →L[ℝ] ℂ) (v : C2) :
    (∫ y, kernelDir v y • A y ∂coordinateMeasure) = -A v := by
  have eq := (fderiv_average_kernel A.continuous (r:=1) one_ne_zero 0 v).symm.trans
    (fderiv_average_input A.contDiff (r:=1) one_ne_zero 0 v)
  simp only [average, inv_one, one_smul, zero_sub, map_neg, smul_neg, integral_neg,
    A.fderiv, integral_smul_const, kernel_mass] at eq
  exact neg_eq_iff_eq_neg.mp eq

def commutator (a g : C2 → ℂ) (r : ℝ) (x : C2) :=
  a x * average kernel g r x - average kernel (fun z => a z*g z) r x

/-- This integral formula extends the derivative of the commutator to
radius zero. Its integrand contains the continuous divided difference. -/
def derivativeError (a g : C2 → ℂ) (v : C2) (r : ℝ) (x : C2) :=
  fderiv ℝ a x v * average kernel g r x +
    ∫ y, kernelDir v y • (slope a r x y * g (x-r • y)) ∂coordinateMeasure

theorem derivativeError_continuous {a g : C2 → ℂ} (ha : ContDiff ℝ 1 a) (hg : Continuous g)
    (v : C2) : Continuous (fun z : ℝ × C2 => derivativeError a g v z.1 z.2) := by
  apply Continuous.add
  · exact (((ha.continuous_fderiv (by norm_num)).comp continuous_snd).clm_apply continuous_const).mul
      (average_continuous kernel_smooth.continuous kernel_compact hg)
  · apply continuous_integral_fixed (K := tsupport (kernelDir v))
    · change Continuous (fun z : (ℝ × C2) × C2 =>
        kernelDir v z.2 • (slope a z.1.1 z.1.2 z.2 * g (z.1.2-z.1.1 • z.2)))
      exact ((kernelDir_continuous v).comp continuous_snd).smul
        ((slope_continuous ha).mul (hg.comp (by fun_prop)))
    · exact kernelDir_compact v
    · intro z y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

theorem derivativeError_zero (a g : C2 → ℂ) (x v : C2) : derivativeError a g v 0 x=0 := by
  unfold derivativeError
  rw [average_kernel_zero]
  simp only [slope_zero, zero_smul, sub_zero, ← smul_mul_assoc, integral_mul_const,
    kernelDir_moment, neg_mul, add_neg_cancel]

private theorem commutator_integral {a g : C2 → ℂ} (ha : ContDiff ℝ 1 a) (hg : Continuous g)
    (r : ℝ) (x v : C2) :
    a x * average (kernelDir v) g r x - average (kernelDir v) (fun z => a z * g z) r x =
      r • ∫ y, kernelDir v y • (slope a r x y * g (x-r • y)) ∂coordinateMeasure := by
  have hz : Continuous (fun y : C2 => x-r • y) := by fun_prop
  have hi : Integrable (fun y => kernelDir v y • g (x-r • y)) coordinateMeasure := integrable_weight (kernelDir_continuous v) (kernelDir_compact v) (hg.comp hz)
  have hj : Integrable (fun y => kernelDir v y • (a (x-r • y)*g (x-r • y))) coordinateMeasure := integrable_weight (kernelDir_continuous v) (kernelDir_compact v)
    ((ha.continuous.fun_mul hg).comp hz)
  unfold average
  rw [←integral_const_mul, ←integral_sub (hi.const_mul _) hj, ←integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  have e := sub_eq_smul_slope ha r x y
  simp only [Complex.real_smul] at e ⊢
  linear_combination ((kernelDir v y : ℝ) : ℂ) * g (x-r • y) * e

theorem fderiv_commutator {a g : C2 → ℂ} (ha : ContDiff ℝ 1 a) (hg : Continuous g)
    {r : ℝ} (hr : r≠0) (x v : C2) :
    fderiv ℝ (commutator a g r) x v = derivativeError a g v r x := by
  have hs {b : C2 → ℂ} (hb : Continuous b) :=
    (average_smooth kernel_smooth kernel_compact hb hr).differentiable (by norm_num) x
  have da := ha.differentiable (by norm_num) x
  have hap : DifferentiableAt ℝ (fun z => a z*average kernel g r z) x := da.mul (hs hg)
  unfold commutator
  rw [fderiv_fun_sub hap (hs (ha.continuous.fun_mul hg)),
    fderiv_fun_mul da (hs hg)]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, fderiv_average_kernel hg hr,
    fderiv_average_kernel (ha.continuous.fun_mul hg) hr]
  have eq := commutator_integral ha hg r x v
  have er : ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by exact_mod_cast (inv_mul_cancel₀ hr)
  unfold derivativeError
  simp only [Complex.real_smul] at eq ⊢
  linear_combination ((r⁻¹:ℝ):ℂ) * eq +
    (∫ y, ((kernelDir v y : ℝ) : ℂ) * (slope a r x y * g (x-r • y)) ∂coordinateMeasure) * er

/-- The first derivative tends to zero at moving chart points. -/
theorem tendsto_fderiv_commutator {a g : C2 → ℂ} (ha : ContDiff ℝ 1 a) (hg : Continuous g)
    {r : ℕ → ℝ} (hn : ∀ n, r n≠0) (hr : Tendsto r atTop (𝓝 0))
    {x : ℕ → C2} {p : C2} (hx : Tendsto x atTop (𝓝 p)) (v : C2) :
    Tendsto (fun n => fderiv ℝ (commutator a g (r n)) (x n) v) atTop (𝓝 0) := by
  have H := ((derivativeError_continuous ha hg v).continuousAt (x := (0,p))).tendsto.comp (hr.prodMk_nhds hx)
  change Tendsto (fun n => derivativeError a g v (r n) (x n)) atTop (𝓝 (derivativeError a g v 0 p)) at H
  simpa only [fderiv_commutator ha hg (hn _), derivativeError_zero] using H

end Ricci5.Kummer.CapSmoothing
