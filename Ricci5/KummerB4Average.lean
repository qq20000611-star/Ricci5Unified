import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # An axial secant and the common regularization of the time velocity -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]


def avg (f : ℝ → P) (h x : ℝ) := ∫ u in (0:ℝ)..1, f (x+h*u)
def secant (f : ℝ → P) (h x : ℝ) := h⁻¹ • (f (x+h)-f x)

variable {h : ℝ} {f g : ℝ → P}

@[simp] theorem avg_zero (f : ℝ → P) (x : ℝ) : avg f 0 x = f x := by simp [avg]

omit [FiniteDimensional ℝ P] in
theorem avg_cont {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ → P} {k x : Y → ℝ}
    (e : Continuous (Function.uncurry f)) (b : Continuous k) (c : Continuous x) :
    Continuous (fun y => avg (f y) (k y) (x y)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun y t => f y (x y+k y*t)) _ continuous_const
  exact e.comp (continuous_fst.prodMk ((c.comp continuous_fst).add
    ((b.comp continuous_fst).mul continuous_snd)))

theorem average_eq (v : h ≠ 0) (d : ∀ x, HasDerivAt f (g x) x)
    (c : Continuous g) (x : ℝ) : avg g h x = secant f h x := by
  rw [avg,intervalIntegral.integral_comp_add_mul g v,mul_zero,add_zero,mul_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (c.intervalIntegrable _ _)]
  rfl

theorem average_deriv (v : h ≠ 0) (c : Continuous f) (x : ℝ) :
    HasDerivAt (avg f h) (secant f h x) x := by
  let F := fun z => ∫ t in (0:ℝ)..z, f t
  have d (z) : HasDerivAt F (f z) z :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  rw [funext (average_eq v d c)]
  have h₁ : HasDerivAt (fun t => F (t+h)) (f (x+h)) x := by
    simpa using! (d (x+h)).scomp x ((hasDerivAt_id' x).add_const h)
  exact (h₁.sub (d x)).const_smul (h⁻¹)
end Weak

end Ricci5.Kummer.Residual
