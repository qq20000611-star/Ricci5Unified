import Ricci5.KummerB4Uncut
import Ricci5.KummerB4CorrectionPowers

/-! # Uncut reference also on the torso with no smallness of the axial aspect ratio -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace SliceData
variable (z : SliceData I X) (u : Points I → ℝ) (x y : X)

def axial (l : I → ℝ) (i : Points I) :=
  (z.shifted l i).axialPairand (z.r i) (z.stretched l i) (z.timeD l i)
    (z.motion l i) (z.motionD l i) (u i) x y

variable {z u} {a : Frame X ι} {p : I → Scale}

theorem exact_HH (h : z.Exact a l) (kt v : Points I → ℝ) (i : Points I) :
    z.uncut a l kt u v i (up x) (up y) = z.axial u x y l i := by
  rw [uncut,Shift.remainder_apply,(h.slice i).HH,q_up,mul_zero,zero_mul,sub_zero]
  rfl

theorem exterior_HH (h : z.Bounds d (Scale.m ∘ p)) (g : H d (Scale.gauge ∘ p) u)
    (e : l = Scale.l ∘ p) (t : ∀ i, (p i).Outside) :
    H d (fun i => (p i).s^2*(p i).pairBudget) (z.axial u x y l) := by
  subst l
  exact (h.axial (l:=Scale.l ∘ p) (fun i => (p i).l_pos.le) g x y).weaken 2
    (by norm_num) fun i => ((p i).pair_axis (t i)).trans
      (mul_le_mul_of_nonneg_left (p i).pair_extra (by norm_num))
end SliceData

end Ricci5.Kummer.Residual
