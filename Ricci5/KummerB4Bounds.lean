import Ricci5.KummerB4Frame

/-! # Uniform scaled Hölder bounds with a different radius and weight for every test pair -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    [NormedAddCommGroup G]

/-- A pair can be taken at any two points of any member of a cover.
    The gap is the scaled parabolic distance to the Hölder power.
    A diagonal test is allowed. -/
structure Grid (I : Type*) where
  gap : I → ℝ
  nonneg : ∀ i, 0 ≤ gap i

abbrev Points (I : Type*) := I × Bool

def H (d : Grid I) (w : I → ℝ) (f : Points I → E) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    (∀ x, ‖f x‖ ≤ C * w x.1) ∧
    (∀ i, ‖f (i,true) - f (i,false)‖ ≤ C * w i * d.gap i)

variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}
namespace H
variable (h : H d w f)

def cost (h : H d w f) : ℝ := h.choose
include h
theorem one : 1 ≤ h.cost := h.choose_spec.1
theorem pos : 0 < h.cost := zero_lt_one.trans_le h.one
theorem val (x : Points I) : ‖f x‖ ≤ h.cost * w x.1 := h.choose_spec.2.1 x
theorem diff (i : I) :
    ‖f (i,true) - f (i,false)‖ ≤ h.cost * w i * d.gap i := h.choose_spec.2.2 i

theorem nonneg (i : I) : 0 ≤ w i :=
  nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h.val (i,true))) h.pos

theorem congr {g : Points I → E} (e : ∀ x, f x = g x) : H d w g := funext e ▸ h
theorem mono (e : ∀ i, w i ≤ u i) : H d u f := by
  refine ⟨h.cost,h.one,fun x => (h.val x).trans ?_,fun i => (h.diff i).trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (e _) h.pos.le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (e i) h.pos.le) (d.nonneg _)

omit h in
theorem val_one {f : Points I → E} (g : H d 1 f) (x : Points I) : ‖f x‖ ≤ g.cost := by
  simpa using g.val x

omit h in
theorem diff_one {f : Points I → E} (g : H d 1 f) (i : I) :
    ‖f (i,true) - f (i,false)‖ ≤ g.cost * d.gap i := by
  simpa using g.diff i
end H

end Ricci5.Kummer.Residual
