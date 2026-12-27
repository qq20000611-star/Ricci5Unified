import Ricci5.KummerB4TestField
import Ricci5.KummerB4PhaseBound

/-! # Scaled axial derivative of the embedded correction in the actual TT moment -/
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
variable {o : Box I X} {C : I → ℝ}


structure Embedded (g : Mesh I (J × U)) (o : Box I X) (w : Field J U (Form X)) : Prop where
  value : ∀ i x y, (o.cut i).1.val (up x) (up y) = observe w.val (g.point i) x y
  axial : ∀ i x y, (o.cut i).1.d axis (up x) (up y) =
    (g.p i.1).s * observe w.axial (g.point i) x y

namespace Embedded
variable (e : Embedded g o w) (h : o.Data g.d g.p C) (a : Frame X ι)
include e h a
omit [MeasurableSpace U] in
theorem size : g.Bound Scale.omega (observe w.val) := by
  apply H.tensor a
  intro x y
  exact ((h.cut_bound.fst.fst.at_const (up x)).at_const (up y)).congr (fun i => e.value i x y)

omit [MeasurableSpace U] in
theorem first : g.Bound Scale.linearSize (observe w.axial) := by
  apply H.tensor a
  intro x y
  have z := (((h.cut_bound.fst.snd.fst.at_const axis).at_const (up x)).at_const (up y)).congr
    (fun i => e.axial i x y)
  have p := H.restore (f:=fun i => observe w.axial (g.point i) x y) (u:=Scale.s ∘ g.p) z
    (fun i => (g.p i).s0)
  exact p.mono (fun i => (div_eq_inv_mul _ _).symm.le)
end Embedded
end Testing

end Ricci5.Kummer.Residual
