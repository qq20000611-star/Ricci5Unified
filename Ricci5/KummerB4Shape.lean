import Ricci5.KummerB4SliceBounds
import Ricci5.KummerB4Count

/-! # Precise scales for the shape operator and its square -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace SliceData
variable {z : SliceData I X}
namespace Bounds
variable (h : z.Bounds d m) (p : ∀ i, 0 ≤ l i)
include h
theorem small : Small m := ⟨h.nonneg,h.decay⟩

include p
theorem shape : H d (l*m) (fun i => (z.shifted l i).firstForm (z.stretched l i)) := by
  exact (h.form.atScale p).congr fun _ => (Shift.slow_form _ _ _).symm

omit p in
theorem acc (x y : X) : H d (l^2*m)
    (fun i => (z.shifted l i).acceleration (z.stretched l i) x y) :=
  ((h.acceleration x y).mulScale (u:=l^2) (fun i => sq_nonneg (l i))).congr fun _ => (Shift.slow_acceleration _ _ _ _ _).symm

omit p in
theorem hh (x y : X) : H d (l^2*m)
    (fun i => Shift.timeHH (z.timeD l i) (z.motion l i) (z.motionD l i) (z.stretched l i) x y) :=
  ((h.timeHH x y).mulScale (u:=l^2) (fun i => sq_nonneg (l i))).congr fun _ => (Shift.slow_time _ _ _ _ _ _ _).symm

theorem square (x : X) (y : Points I → X) (v : H d 1 y) :
    H d (l^2*m) (fun i => (z.shifted l i).firstForm (z.stretched l i) x
      (z.r i ((z.shifted l i).firstForm (z.stretched l i) (y i)))) := by
  have e := h.shape p
  apply ((e.at_const x).eval (h.dual.apply_left (e.apply_right v))).mono
  intro i
  simp only [Pi.mul_apply,Pi.pow_apply]
  rw [mul_mul_mul_comm,←sq,←sq]
  exact mul_le_mul_of_nonneg_left (h.small.sq i) (sq_nonneg _)

theorem trace (a : Frame X ι) :
    H d (l^2*m) (fun i => a.trace (z.r i)
      (((z.shifted l i).split (z.stretched l i)).square (z.r i))) := by
  apply H.sum (A:=fun j i => (z.shifted l i).firstForm (z.stretched l i) (a.e j)
    (z.r i ((z.shifted l i).firstForm (z.stretched l i) (z.r i (a.l j)))))
    (fun i => mul_nonneg (sq_nonneg (l i)) (h.nonneg i))
  exact fun j => h.square p _ _ (h.dual.at_const (a.l j))
end Bounds

end SliceData

end Ricci5.Kummer.Residual
