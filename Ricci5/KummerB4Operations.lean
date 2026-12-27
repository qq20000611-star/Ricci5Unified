import Ricci5.KummerB4Weight

/-! # Pointwise operations at a fixed weight -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [FiniteDimensional ℝ E]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}
variable [FiniteDimensional ℝ F]

namespace H
variable {A : Points I → Lin E F}
theorem apply_right (h : H d w A) (k : H d 1 f) :
    H d w (fun x => A x (f x)) := by simpa only [mul_one] using h.eval k

theorem apply_left (h : H d 1 A) (k : H d w f) :
    H d w (fun x => A x (f x)) := by simpa only [one_mul] using h.eval k

theorem at_const (h : H d w A) (x : E) : H d w (fun i => A i x) :=
  h.apply_right (const _ _)

theorem mul_left {k p : Points I → ℝ} (h : H d 1 k) (v : H d w p) :
    H d w (fun i => k i * p i) := by simpa only [one_mul] using h.mul v

theorem mul_right {k p : Points I → ℝ} (h : H d w k) (v : H d 1 p) :
    H d w (fun i => k i * p i) := by simpa only [mul_one] using h.mul v

theorem times {p : Points I → ℝ} (h : H d w p) (c : ℝ) :
    H d w (fun i => c * p i) := (const _ _).mul_left h
end H

end Ricci5.Kummer.Residual
