import Ricci5.KummerB4Shape

/-! # The unspliced pairing integrand at its sharp two axial weights -/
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
include p
theorem partial_q (x y : X) :
    H d (l*m) (fun i => (z.stretched l i).d axis (up x) (up y)) := by
  refine (((h.ordinary.at_const (up x)).at_const (up y)).mulScale p).congr ?_
  intro i
  simp [stretched,Jet.slow_d]

theorem axial {e : I → ℝ} {u : Points I → ℝ} (a : H d e u) (x y : X) :
    H d (l^2*m + e*(l*m)) (fun i =>
      (z.shifted l i).axialPairand (z.r i) (z.stretched l i) (z.timeD l i)
        (z.motion l i) (z.motionD l i) (u i) x y) := by
  have q := ((h.hh (l:=l) x y).sub (h.acc (l:=l) x y)).add
    (h.square p x (fun _ => y) (H.const _ _))
  have r := a.mul (h.partial_q p x y)
  refine (q.add' r.neg).congr fun i => ?_
  simp only [Shift.axialPairand,Shift.firstForm_apply,sub_eq_add_neg]
end Bounds

end SliceData

end Ricci5.Kummer.Residual
