import Ricci5.KummerB4Embedded

/-! # HH density error in the tube with no cost for the leading axial drift -/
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


def Matches (g : Mesh I (J × U)) (a : Frame X ι) (o : Box I X) (R P : J → U → Form X) :=
  (∀ x y i, o.val a (up x) (up y) i = g.read (observe R) x y i) ∧
  (∀ x y i, o.lin a (up x) (up y) o.cut i = g.read (observe P) x y i)

def Reference (g : Mesh I (J × U)) (z : SliceData I X) (u : Points I → ℝ)
    (l : I → ℝ) (A : J → U → Form X) :=
  ∀ x y, z.axial u x y l = g.read (observe A) x y

omit [MeasurableSpace U] in
theorem tube (a : Frame X ι) (h : o.Data g.d g.p C) (s : o.Sound g.d)
    (m : Matches g a o R P) (u : Embedded g o w)
    {z : SliceData I X} (e : Reference g z o.z.u o.z.l A)
    (t : z = o.z.family ∧ z.Exact a o.z.l ∨
      z.Bounds g.d (Scale.m ∘ g.p) ∧ ∀ i, (g.p i).Outside) :
    Sizes g w R A P := by
  refine ⟨Mesh.read_bound a ?_,u.size (a:=a) h,u.first (a:=a) h⟩
  intro x y
  refine (h.phase_bound s x y a t).congr ?_
  intro i
  rw [Box.phase,m.1,m.2,e]
  simp only [Mesh.read,observe,error,sub_apply]
  ring
end Testing

end Ricci5.Kummer.Residual
