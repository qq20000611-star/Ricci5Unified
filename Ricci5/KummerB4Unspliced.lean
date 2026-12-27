import Ricci5.KummerB4Drift
import Ricci5.KummerB4Horizontal
import Ricci5.KummerB4VerticalRicci

/-! # The unspliced operator on all three blocks -/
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

def reference :=
  b.operator a.axial k g (sharpBlock k r) g (sharpBlock k r)
    (block kt dt) F c dc (d • axis) (axisD d')

theorem reference_eq (x y : Space X) :
    b.reference a k r g kt dt F c dc d d' x y =
    b.corrected kt dt F c dc d d' g x y +
      2*k*ricci a.axial (b.split g) (sharpBlock k r) x y := by
  rw [reference,operator,modified_self,corrected]; ring

/-- The expression to be paired with exact kernel tensors. -/
def axialPairand (x y : X) :=
  timeHH dt c dc g x y - b.acceleration g x y + b.flow g x (r (b.firstForm g y)) -
    d * g.d axis (up x) (up y)

variable {a k r g}
structure Exact (b : Shift X) (a : Frame X ι) (k : ℝ) (r : Sharp X)
    (g : Jet (Space X)) : Prop where
  lapse : 0 < k
  normal : g.Orthogonal k
  sym : b.Sym
  metric : g.leaf.Metric r
  flat : ∀ x y, ricci a g.leaf r x y = 0
  tt : (b.split g).TT r a

namespace Exact
variable {b} (h : b.Exact a k r g)
include h

theorem split : (b.split g).Orthogonal k := b.split_orthogonal h.sym h.normal
theorem fibre : (b.split g).leaf.Metric r := by rw [b.split_leaf]; exact h.metric

theorem HH (x y : X) :
    b.reference a k r g kt dt F c dc d d' (up x) (up y) =
    b.axialPairand r g dt c dc d x y := by
  rw [reference_eq,corrected_HH,h.split.tangential_ricci h.fibre h.lapse h.tt,
    b.split_leaf,h.flat,b.split_Q,axialPairand]
  change _ + (_ - _ + (b.split g).S x (r (b.firstForm g y))) = _
  rw [b.split_S]
  ring

theorem mixed (x : X) :
    b.reference a k r g kt dt F c dc d d' axis (up x) =
    g.leaf.val F x - g.leaf.val (d • b.d axis + d' • b.β) x := by
  rw [reference_eq,corrected_0H _ _ _ _ _ _ _ _ h.normal,
    h.split.mixed_zero h.fibre h.lapse h.tt,mul_zero,add_zero]

theorem normal_block :
    b.reference a k r g kt dt F c dc d d' axis axis =
    kt - 2*k*d' - k * a.trace r ((b.split g).square r) / 2 := by
  rw [reference_eq,corrected_00 _ _ _ _ _ _ _ _ h.normal,
    h.split.normal_ricci h.fibre h.lapse h.tt]
  ring

end Exact

end Shift

end Ricci5.Kummer.Residual
