import Ricci5.KummerA6Derivative

/-! # Zero-data energy comparison on a closed strip with only interior derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Time
open Sewing
open scoped ContDiff
variable {a b x y l r t ε : ℝ} {f g v : ℝ → ℝ}

theorem zero {M : ℝ} (c : ContinuousOn f (Icc a b)) (i : f a = 0)
    (h : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) (p : ∀ t ∈ Ioo a b, g t ≤ M*f t)
    (x : ℝ) (k : x ∈ Icc a b) : f x ≤ 0 := by
  let w := fun t => Real.exp (-M*t) * f t
  have d (t) (j : t ∈ interior (Icc a b)) :
      HasDerivAt w (Real.exp (-M*t)*(-M)*f t+Real.exp (-M*t)*g t) t := by
    rw [interior_Icc] at j
    have z := (((hasDerivAt_id' t).const_mul (-M)).exp.mul (h t j))
    rw [mul_one] at z
    exact z
  have m : AntitoneOn w (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (ContinuousOn.mul (by fun_prop) c) (fun t j => (d t j).differentiableAt.differentiableWithinAt) ?_
    intro t j
    rw [(d t j).deriv]
    rw [interior_Icc] at j
    nlinarith only [mul_le_mul_of_nonneg_left (p t j) (Real.exp_pos (-M*t)).le]
  have z := m ⟨le_rfl,k.1.trans k.2⟩ k k.1
  unfold w at z
  rw [i,mul_zero] at z
  exact nonpos_of_mul_nonpos_right z (Real.exp_pos _)

end Time

end Ricci5.A6
