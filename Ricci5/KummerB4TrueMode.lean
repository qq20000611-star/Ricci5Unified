import Ricci5.KummerB4PairExterior
import Ricci5.KummerB4RowIntegrals
import Ricci5.KummerB4OuterCharts

/-! # The true HH pairing in the scale-L axial-time Hölder norm -/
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


def Patch (g : Mesh I (J × U)) (a : Frame X ι) (Z : Field J U (Dual (Form X)))
    (w : Field J U (Form X)) (R A P : J → U → Form X) :=
  Tester g Z ∧ (Nonempty (Outside g a w R A P) ∨ ∃ o : Box I X, ∃ C z,
    o.Data g.d g.p C ∧ o.Sound g.d ∧ Matches g a o R P ∧ Embedded g o w ∧
    Reference g z o.z.u o.z.l A ∧
      (z = o.z.family ∧ z.Exact a o.z.l ∨
        z.Bounds g.d (Scale.m ∘ g.p) ∧ ∀ i, (g.p i).Outside))

omit [MeasurableSpace U] in
theorem Patch.control (p : Patch g a Z w R A P) :
    g.Bound Scale.bill (observe (density Z w R A P)) := by
  apply point_bound p.1
  rcases p.2 with u | ⟨o,C,z,e,t,k,v,b,l⟩
  · exact (Classical.choice u).bound
  exact tube a e t k v b l

variable [IsFiniteMeasure μ] {α K : ℝ} {y : Rows I U J}

theorem true_mode (e : 0 ≤ α) (geom : y.Geometry μ K)
    (m : Observed κ a μ Z w R A P)
    (p : (y.samples α).Atlas (fun g => Patch g a Z w R A P)) :
    H (y.large α) (y.weight α) (fun i =>
      pairing μ Z.val R (y.point i) - pairing μ Z.val A (y.point i)) := by
  obtain ⟨n,b,t,l⟩ := p
  have h : (y.samples α).Bound Scale.bill (observe (density Z w R A P)) :=
    Mesh.merge b t (fun j => Patch.control (l j))
  exact (Rows.integrate (F:=density Z w R A P) e geom m.integrable h).congr
    fun i => m.formula (y.point i)
end Testing

end Ricci5.Kummer.Residual
