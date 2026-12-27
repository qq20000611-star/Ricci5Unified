import Ricci5.KummerB4Reassemble

/-! # Reference and pure lapse subtraction in the normal chart -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
namespace Shift
variable (b : Shift X)
variable (a : Frame X ι) (k : ℝ) (r : Sharp X) (g : Jet (Space X))
    (kt : ℝ) (dt : Form X) (F c : X) (dc : Lin (Space X) X) (d d' : ℝ)

def remainder : Form (Space X) :=
  (evolutionForm g (block kt dt) F c dc -
    lieForm g (d • axis) (b.insert (d • axis) (axisD d'))) +
    (2*k) • ricciForm a.axial (b.split g) (sharpBlock k r) -
    block (kt-2*k*d') 0

theorem remainder_apply (x y : Space X) :
    b.remainder a k r g kt dt F c dc d d' x y =
    b.reference a k r g kt dt F c dc d d' x y - (kt - 2*k*d') * q x * q y := by
  rw [reference_eq,remainder,sub_apply,sub_apply,block_apply,zero_apply,zero_apply,add_zero]
  rfl

theorem remainder_sym (h : b.Exact a k r g) (e : ∀ x y, dt x y = dt y x) (x y : Space X) :
    b.remainder a k r g kt dt F c dc d d' x y =
    b.remainder a k r g kt dt F c dc d d' y x := by
  have m := h.split.metric h.fibre h.lapse
  have p (x y : Space X) : block kt dt x y = block kt dt y x := by
    rw [block_apply,block_apply,e]; ring
  rw [remainder_apply,remainder_apply,reference_eq,reference_eq,corrected,corrected,
    evolution_sym h.normal.toSym p _ _ _ x y,lie_sym h.normal.toSym _ _ x y,m.ricci_sym _ x y]
  ring

end Shift

end Ricci5.Kummer.Residual
