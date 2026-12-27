import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The radial interpolation is made in the square of the radial momentum.
This makes its volume defect an exact derivative with a controlled sign and
compact support. The argument x is squared flat radius, S the squared gluing
radius, and a the Eguchi–Hanson length scale. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Ricci5.Kummer.Radial

def cutoff (u : ℝ) : ℝ := 1-Real.smoothTransition (u-1)

theorem cutoff_smooth : ContDiff ℝ (⊤ : ℕ∞) cutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem cutoff_nonneg (u : ℝ) : 0≤cutoff u := sub_nonneg.mpr (Real.smoothTransition.le_one _)
theorem cutoff_le_one (u : ℝ) : cutoff u≤1 := sub_le_self _ (Real.smoothTransition.nonneg _)

theorem cutoff_inner {u : ℝ} (hu : u≤1) : cutoff u=1 := by
  rw [cutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu),sub_zero]

theorem cutoff_outer {u : ℝ} (hu : 2≤u) : cutoff u=0 := by
  rw [cutoff,Real.smoothTransition.one_of_one_le (by linarith),sub_self]

theorem deriv_cutoff_inner {u : ℝ} (hu : u<1) : deriv cutoff u=0 := by
  have he : cutoff =ᶠ[𝓝 u] fun _ => 1 := (gt_mem_nhds hu).mono fun _ h => cutoff_inner h.le
  rw [he.deriv_eq]; simp

theorem deriv_cutoff_outer {u : ℝ} (hu : 2<u) : deriv cutoff u=0 := by
  have he : cutoff =ᶠ[𝓝 u] fun _ => 0 := (lt_mem_nhds hu).mono fun _ h => cutoff_outer h.le
  rw [he.deriv_eq]; simp

theorem exists_derivative_bound : ∃ M : ℝ, 0≤M ∧ ∀ u, |deriv cutoff u|≤M := by
  have hc := cutoff_smooth.continuous_deriv (by simp)
  obtain ⟨x,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (1:ℝ)≤2)) hc.abs.continuousOn
  refine ⟨_,abs_nonneg (deriv cutoff x),fun u => ?_⟩
  by_cases h : u<1
  · rw [deriv_cutoff_inner h,abs_zero]; exact abs_nonneg _
  by_cases k : 2<u
  · rw [deriv_cutoff_outer k,abs_zero]; exact abs_nonneg _
  exact hmax ⟨le_of_not_gt h,le_of_not_gt k⟩

def momentum (a S x : ℝ) := Real.sqrt (x^2+a^4*cutoff (x/S))
def density (a S x : ℝ) := 1+a^4/(2*S*x)*deriv cutoff (x/S)

theorem momentum_pos (a S : ℝ) {x : ℝ} (hx : 0<x) : 0<momentum a S x :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (mul_nonneg (by positivity) (cutoff_nonneg _)))

theorem momentum_sq (a S x : ℝ) : momentum a S x ^ 2=x^2+a^4*cutoff (x/S) :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (cutoff_nonneg _)))

theorem inner_model (a : ℝ) {S x : ℝ} (hS : 0<S) (hx : x<S) :
    momentum a S x=Real.sqrt (x^2+a^4) ∧ density a S x=1 := by
  have h := (div_lt_one hS).mpr hx
  simp [momentum,density,cutoff_inner h.le,deriv_cutoff_inner h]

theorem outer_model (a : ℝ) {S x : ℝ} (hS : 0<S) (hx : 2*S<x) :
    momentum a S x=x ∧ density a S x=1 := by
  have h : 2<x/S := (lt_div_iff₀ hS).mpr hx
  have hx' : 0≤x := by linarith
  simp [momentum,density,cutoff_outer h.le,deriv_cutoff_outer h,Real.sqrt_sq hx']

private theorem scaled_cutoff_deriv (S x : ℝ) :
    HasDerivAt (fun t : ℝ => cutoff (t/S)) (deriv cutoff (x/S)/S) x := by
  have h := (cutoff_smooth.differentiable (by simp) (x/S)).hasDerivAt
  simpa [Function.comp_def,div_eq_mul_inv] using h.comp x ((hasDerivAt_id x).div_const S)

/-- Q times Q' divided by squared radius is the complex determinant in flat coordinates. -/
theorem momentum_derivative (a : ℝ) {S x : ℝ} (hS : 0<S) (hx : 0<x) :
    HasDerivAt (momentum a S) (x*density a S x/momentum a S x) x := by
  have hd := ((hasDerivAt_id x).pow 2).add ((scaled_cutoff_deriv S x).const_mul (a^4))
  have hn : 0<x^2+a^4*cutoff (x/S) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (mul_nonneg (by positivity) (cutoff_nonneg _))
  convert hd.sqrt hn.ne' using 1
  · rfl
  change x*density a S x/momentum a S x = _
  unfold momentum density
  try dsimp
  field_simp [hS.ne',hx.ne',(Real.sqrt_pos.mpr hn).ne']

theorem density_error (a M : ℝ) {S x : ℝ} (hS : 0<S) (hx : 0<x)
    (hM : 0≤M) (hb : ∀ u, |deriv cutoff u|≤M) :
    |density a S x-1| ≤ a^4*M/(2*S^2) := by
  by_cases hi : x<S
  · rw [(inner_model a hS hi).2,sub_self,abs_zero]
    positivity
  have hle : S≤x := le_of_not_gt hi
  simp only [density,add_sub_cancel_left,abs_mul,abs_of_nonneg (show 0≤a^4/(2*S*x) by positivity)]
  calc
    _ ≤ a^4/(2*S*x)*M := mul_le_mul_of_nonneg_left (hb _) (by positivity)
    _ = (a^4*M)/(2*S*x) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by positivity) hM) (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hle hS.le])

theorem density_positive {a S M : ℝ} (hS : 0<S) (hM : 0≤M) (hb : ∀ u, |deriv cutoff u|≤M)
    (hscale : a^4*M<2*S^2) {x : ℝ} (hx : 0<x) : 0<density a S x := by
  have h := (abs_le.mp (density_error a M hS hx hM hb)).1
  have k : a^4*M/(2*S^2)<1 := (div_lt_one (by positivity)).mpr hscale
  linarith

/-- The signed defect is independent of the cutoff scale. The radial volume
factor in four real dimensions is proportional to x dx. -/
theorem integrated_defect (a : ℝ) {S : ℝ} (hS : 0<S) :
    (∫ x in S..2*S, x*(density a S x-1))= -(a^4)/2 := by
  let f (x : ℝ) := (a^4/2)*cutoff (x/S)
  let g (x : ℝ) := (a^4/2)*(deriv cutoff (x/S)/S)
  have hd (x : ℝ) : HasDerivAt f (g x) x := (scaled_cutoff_deriv S x).const_mul _
  have hc : Continuous g := continuous_const.mul (((cutoff_smooth.continuous_deriv (by simp)).comp
    (continuous_id.div_const S)).div_const S)
  calc
    _ = ∫ x in S..2*S, g x := by
      apply intervalIntegral.integral_congr
      intro x hx
      have h : 0<x := hS.trans_le ((uIcc_of_le (by linarith : S≤2*S)) ▸ hx).1
      dsimp only [g,density]
      field_simp [h.ne',hS.ne']
      ring
    _ = f (2*S)-f S := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)
    _ = _ := by
      dsimp only [f]
      rw [mul_div_cancel_right₀ _ hS.ne',div_self hS.ne',cutoff_outer le_rfl,cutoff_inner le_rfl]
      ring

/-- The two coefficients in the complex Hessian of a radial potential are
its slope and the derivative of that slope. -/
theorem potential_slope_derivative (a : ℝ) {S x : ℝ} (hS : 0<S) (hx : 0<x) :
    HasDerivAt (fun t => momentum a S t/t)
      (density a S x/momentum a S x-momentum a S x/x^2) x := by
  convert (momentum_derivative a hS hx).div (hasDerivAt_id x) hx.ne' using 1 <;> try rfl
  try dsimp
  field_simp [hx.ne',(momentum_pos a S hx).ne']

end Ricci5.Kummer.Radial
