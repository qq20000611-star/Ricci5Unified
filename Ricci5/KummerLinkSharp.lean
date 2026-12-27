import Ricci5.KummerLinkClosure

/-! The two invariant Hopf forms attain opposite equalities, with positive energy in the Euler normalization. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


def hopf (b : Bool) : Form :=
  ![fun _ => 0, fun z => if b then 1 else cos z.1, fun z => if b then cos z.1 else 1]

theorem hopf_values (b : Bool) (z : Angle) :
    wedge (hopf b) z = (if b then 1 else -1) * sin z.1 ∧
    density (hopf b) z = sin z.1 := by
  have e (x : ℝ) : deriv (fun t => cos t) x = -sin x := (hasDerivAt_cos x).deriv
  have h (x : ℝ) : sin x ^ 2 / sin x = sin x := by
    by_cases hs : sin x = 0
    · simp [hs]
    field_simp
  cases b <;>
    change _ ∧ (_ + _ + _ ^ 2) / sin z.1 = sin z.1
  all_goals
    unfold wedge dot
    simp [exterior, hopf, dx, dy, dz, e, deriv_const]
  all_goals
    first
    | exact h _
    | rw [show sin z.1 ^ 2 * sin z.1 ^ 2 + (cos z.1 * sin z.1) ^ 2 = sin z.1 ^ 2 by
            nlinarith only [congrArg (fun t => t * sin z.1 ^ 2) (sin_sq_add_cos_sq z.1)], h]

theorem sine_integral : integral (fun z => sin z.1) = 2*(2*π)^2 := by
  have h : (∫ x in polar, sin x) = 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le]
    have d (x : ℝ) : HasDerivAt (fun t => -cos t) (sin x) x := by
      simpa only [neg_neg] using! (hasDerivAt_cos x).neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      (continuous_sin.intervalIntegrable _ _)]
    norm_num
  rw [eq_integral (f := fun z => sin z.1) (continuous_sin.comp continuous_fst).continuousOn]
  have hl : 0 ≤ 2*π := by positivity
  simp only [setIntegral_const, volume_real_Icc, sub_zero, max_eq_left hl, smul_eq_mul,
    integral_const_mul, h]
  ring

theorem sharp (b : Bool) :
    integral (wedge (hopf b)) = (if b then 1 else -1) * (2*(2*π)^2) ∧
    integral (density (hopf b)) = 2*(2*π)^2 := by
  have e : density (hopf b) = (fun z => sin z.1) := funext (fun z => (hopf_values b z).2)
  have h : wedge (hopf b) = (fun z => (if b then 1 else -1) * sin z.1) :=
    funext (fun z => (hopf_values b z).1)
  rw [e, h, sine_integral]
  exact ⟨(integral_const_mul _ _).trans (congrArg _ sine_integral), rfl⟩


end Ricci5.EguchiHanson.Link.Mode
