import Ricci5.KummerB4Evaluation
import Ricci5.KummerB4Parabolic

/-! # Recover chart equalities from the undilated physical data -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

structure Physical (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  base : Base X
  rate : Form (Space X)
  inserted : ChangeField X
  inverse : Sharp (Space X)
  fiber : Jet X
  sharp : Sharp X
  w : ChangeField X

namespace Physical
variable (h : Physical X) (a : Frame X ι)
def combined (x y : Space X) :=
  Base.value a.axial x y h.base h.rate h.inserted h.inverse
def heat (x y : Space X) :=
  interior a h.fiber h.sharp h.base.speed h.w.1 h.w.2 x y

structure Scaled (s : ℝ) (o : Box I X) (i : Points I) : Prop where
  base : o.z.actual i = h.base.dilate s
  rate : o.z.rate i = s^2 • h.rate
  lifted : o.v i + o.cut i = h.inserted.dilate s
  inverse : o.r i = h.inverse
  fiber : o.j i = h.fiber.dilate s
  sharp : o.b i = h.sharp
  speed : o.z.family.k i = h.base.speed
  change : o.w i = h.w.dilate s

variable {h} {s : ℝ} {o : Box I X} {i : Points I} (b : h.Scaled s o i)
include b

theorem Scaled.combined (x y : Space X) :
    o.val a x y i = s^2 * h.combined a x y := by
  rw [Box.val,b.base,b.rate,b.lifted,b.inverse]
  exact Base.dilate_value _ _ _ _ _ _ _ _

theorem Scaled.heat (x y : Space X) :
    o.lin a x y o.w i = s^2 * h.heat a x y := by
  rw [Box.lin,b.fiber,b.sharp,b.speed,b.change]
  exact dilate_interior _ _ _ _ _ _ _ _ _
end Physical

end Ricci5.Kummer.Residual
