import Ricci5.KummerB4PairTube
import Ricci5.KummerB4RegularPull

/-! # Comparison on the rest of the fibre, including the fixed torso -/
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


structure Outside (g : Mesh I (J × U)) (a : Frame X ι)
    (w : Field J U (Form X)) (R A P : J → U → Form X) where
  z : SliceData I X
  u : Points I → ℝ
  range : ∀ i, (g.p i).Outside
  reference : Reference g z u (Scale.l ∘ g.p) A
  gauge : H g.d (Scale.gauge ∘ g.p) u
  exact : z.Bounds g.d (Scale.m ∘ g.p)
  full : Points I → Form (Space X)
  regular : Pull a.axial g.d (Scale.ε ∘ g.p) full
  block : ∀ i x y, full i (up x) (up y) = observe R (g.point i) x y
  field : ∀ i, observe w.val (g.point i) = 0
  derivative : ∀ i, observe w.axial (g.point i) = 0
  linear : ∀ i, observe P (g.point i) = 0

omit [MeasurableSpace U] in
theorem Outside.bound (e : Outside g a w R A P) : Sizes g w R A P := by
  have r : g.Bound Scale.pairBudget (observe R) := by
    apply H.tensor a
    intro x y
    have z := e.regular.bound ⟨fun i => (g.p i).nn,fun i => (g.p i).small⟩
    exact (((z.at_const (up x)).at_const (up y)).mono
      (fun i => le_add_of_nonneg_right (g.p i).slack_pos.le)).congr (fun i => e.block i x y)
  have t : g.Bound Scale.pairBudget (observe A) := by
    apply Mesh.read_bound a
    intro x y
    rw [←e.reference]
    exact SliceData.exterior_HH x y e.exact e.gauge rfl e.range
  refine ⟨?_,Mesh.vanish (fun i => (g.p i).omega_pos.le) e.field,Mesh.vanish
    (fun i => (div_pos (g.p i).omega_pos (g.p i).s0).le) e.derivative⟩
  refine (H.sub r t).congr fun i => ?_
  have v := e.linear i
  simp only [Function.comp_apply,observe,error] at v ⊢
  rw [v,sub_zero]
end Testing

end Ricci5.Kummer.Residual
