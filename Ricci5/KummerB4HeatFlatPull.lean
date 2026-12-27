import Ricci5.KummerB4HeatLaplacianSymmetry
import Ricci5.KummerB4Exterior

/-! # Naturality under a constant orthogonal change of flat coordinates -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

open Ricci5.Kummer.AxisHeat
namespace FlatCylinder
variable {Ξ : Type*}
namespace Slabs
variable {a : Slabs Ξ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V ≃ₗ[ℝ] E}
variable {v : a.Domain → Jet V} {u : a.Domain → Form V}
variable [FiniteDimensional ℝ V] {ξ : Ξ} {F G : a.Domain → Form V}
variable {ι : Type*} [Fintype ι] {f : Form V} {b : Sharp V}
  {k : a.Domain → ℝ} {A : Frame V ι}

def reflectChart (φ : V ≃ₗ[ℝ] E) : Change V :=
  ⟨flip φ,0,0,by intros; simp,by intros; simp,by intros; simp⟩

theorem flat_pulls (d : Euclidean φ f) :
    (reflectChart φ).Pulls (Jet.const f) (Jet.const f) := by
  refine ⟨fun x y => (d.invert _ _).symm,?_,?_⟩
  · intros
    simp [reflectChart,Jet.const,Jet.d]
  intros
  simp [reflectChart,Jet.const,Jet.d,Jet.dd]

namespace Differentiated
variable (j : a.Differentiated φ v u) (h : a.Invariant φ fun n => (v n).val)
include j h

theorem pulls (d : Euclidean φ f) (ξ : Ξ) (z : Y) :
    (reflectChart φ).Pulls (Jet.const f + v (a.point ξ (mirror z))) (Jet.const f + v (a.point ξ z)) := by
  constructor
  · intro x y
    exact congrArg₂ (·+·) (d.invert x y).symm (h ξ z x y).symm
  · intro r x y
    simpa [reflectChart,Jet.const,Jet.d] using (j.first h ξ z r x y).symm
  intro t r x y
  simpa [reflectChart,Jet.const,Jet.dd] using (j.second h ξ z t r x y).symm

theorem modified_inv (d : Euclidean φ f) (m : (Jet.const f).Metric b) (A : Frame V ι)
    (q : ∀ i, (Jet.const f + v i).Metric (RegularGrid.inv f v i))
    (ξ : Ξ) (z : Y) (x y : V) :
    modified A (Jet.const f) b (Jet.const f + v (a.point ξ (mirror z)))
      (RegularGrid.inv f v (a.point ξ (mirror z))) (flip φ x) (flip φ y) =
    modified A (Jet.const f) b (Jet.const f + v (a.point ξ z))
      (RegularGrid.inv f v (a.point ξ z)) x y :=
  ((j.pulls h d ξ z).natural (q _) (q _) (flat_pulls d) m m A x y).symm

end Differentiated

end Slabs

end FlatCylinder

end Ricci5.Kummer.Residual
