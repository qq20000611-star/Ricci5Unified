import Ricci5.KummerB4Mesh
import Ricci5.KummerB4LogBudget
import Ricci5.KummerB4Observable

/-! # Pointwise tester and material derivative bounds for the exact pairing -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι κ J U : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace U]
open MeasureTheory Green
open scoped NNReal
variable {a : Frame X ι} {μ : Measure U}
    {Z : Field J U (Dual (Form X))} {w : Field J U (Form X)} {P : J → U → Form X}

variable {R A : J → U → Form X}
variable {I : Type*} {g : Mesh I (J × U)}


def observe {B : Type*} (f : J → U → B) (i : J × U) := f i.1 i.2

structure Tester (g : Mesh I (J × U)) (Z : Field J U (Dual (Form X))) : Prop where
  value : g.Bound Scale.mode (observe Z.val)
  time : g.Bound Scale.timeSize (observe Z.time)
  axial : g.Bound Scale.axialSize (observe Z.axial)
  square : g.Bound Scale.timeSize (observe Z.square)

structure Sizes (g : Mesh I (J × U)) (w : Field J U (Form X)) (R A P : J → U → Form X) : Prop where
  error : g.Bound Scale.pairBudget (observe (error R A P))
  field : g.Bound Scale.omega (observe w.val)
  derivative : g.Bound Scale.linearSize (observe w.axial)

omit [MeasurableSpace U] in
theorem point_bound (t : Tester g Z) (s : Sizes g w R A P) :
    g.Bound Scale.bill (observe (density Z w R A P)) := by
  unfold Mesh.Bound
  have a : g.Bound Scale.bill (observe (component Z.val (error R A P))) :=
    H.eval t.value s.error
  have b : g.Bound Scale.bill (observe (component Z.time w.val)) :=
    (H.eval t.time s.field).mono fun i => (g.p i).test_time
  have c : g.Bound Scale.bill (observe (component Z.axial w.axial)) :=
    (H.eval t.axial s.derivative).mono fun i => (g.p i).test_mixed
  have d : g.Bound Scale.bill (observe (component Z.square w.val)) :=
    (H.eval t.square s.field).mono fun i => (g.p i).test_time
  exact ((H.sub a b).add (H.times c 2)).add d
end Testing

end Ricci5.Kummer.Residual
