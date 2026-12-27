import Ricci5.KummerProductAtlasArc

/-! # Reflected lifts of angular variables -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer
open scoped Manifold
variable {x y : Circle} {t z w : ℝ}

def Arc.opposite (a : Arc) : Arc where
  map := ((Homeomorph.inv Circle).toOpenPartialHomeomorph.trans a.map).trans
    (Homeomorph.neg ℝ).toOpenPartialHomeomorph
  inv t := by
    change (a.map.symm (-t))⁻¹ = _
    rw [a.inv,Circle.exp_neg,inv_inv]

theorem Arc.reflect (a : Arc) (m : x ∈ a.map.source) :
    x⁻¹ ∈ a.opposite.map.source ∧ a.opposite.map x⁻¹ = -a.map x := by
  change ((x⁻¹ ∈ Set.univ ∧ (x⁻¹)⁻¹ ∈ a.map.source) ∧ _ ∈ Set.univ) ∧
    -a.map (x⁻¹)⁻¹ = _
  rw [inv_inv]
  exact ⟨⟨⟨trivial,m⟩,trivial⟩,rfl⟩

abbrev G := Multiplicative (Tip × ZMod 2)
def mirror (g : G) (x : Circle) := if g.toAdd.2 = 0 then x else x⁻¹
def angle (g : G) : ℝ ≃L[ℝ] ℝ :=
  if g.toAdd.2 = 0 then .refl ℝ ℝ else .neg ℝ
def moveArc (g : G) (a : Arc) := if g.toAdd.2 = 0 then a else a.opposite

theorem mirror_comp (g h : G) (x : Circle) : mirror h (mirror g x) = mirror (g*h) x := by
  simp only [mirror,show (g*h).toAdd.2 = g.toAdd.2 + h.toAdd.2 from rfl]
  generalize g.toAdd.2 = i
  generalize h.toAdd.2 = j
  fin_cases i <;> fin_cases j <;> first | rfl | exact inv_inv x

theorem angle_comp (g h : G) (z : ℝ) : angle h (angle g z) = angle (g*h) z := by
  simp only [angle,show (g*h).toAdd.2 = g.toAdd.2 + h.toAdd.2 from rfl]
  generalize g.toAdd.2 = i
  generalize h.toAdd.2 = j
  fin_cases i <;> fin_cases j <;> first | rfl | exact neg_neg z

theorem arc_eval (g : G) {a : Arc} (m : x ∈ a.map.source) :
    mirror g x ∈ (moveArc g a).map.source ∧
    (moveArc g a).map (mirror g x) = angle g (a.map x) := by
  by_cases h : g.toAdd.2 = 0
  · simp [moveArc,mirror,angle,h,m]
  simpa [moveArc,mirror,angle,h] using a.reflect m

end Ricci5.ProductAtlas
