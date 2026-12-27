import Ricci5.KummerProductAtlasMove

/-! # Composition laws for the matched charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer
open scoped Manifold
variable {x y : Circle} {t z w : ℝ}

open Kummer.AxisHeat
variable [FlatShape]

omit [FlatShape] in
theorem opposite_twice (a : Arc) : a.opposite.opposite = a := by
  have e : a.opposite.opposite.map = a.map := by
    apply OpenPartialHomeomorph.ext
    · intro x
      change - -a.map (x⁻¹)⁻¹ = _
      rw [neg_neg,inv_inv]
    · intro t
      rw [Arc.inv,Arc.inv]
    · ext x
      change ((x ∈ Set.univ ∧ ((x⁻¹ ∈ Set.univ ∧ (x⁻¹)⁻¹ ∈ a.map.source) ∧
        _ ∈ Set.univ)) ∧ _ ∈ Set.univ) ↔ _
      simp
  exact (show ∀ a b : Arc, a.map = b.map → a = b by
    rintro ⟨m,f⟩ ⟨n,h⟩ e
    cases e; rfl) _ _ e

omit [FlatShape] in
theorem arc_comp (g h : G) (a : Arc) : moveArc h (moveArc g a) = moveArc (g*h) a := by
  simp only [moveArc,show (g*h).toAdd.2 = g.toAdd.2 + h.toAdd.2 from rfl]
  generalize g.toAdd.2 = i
  generalize h.toAdd.2 = j
  fin_cases i <;> fin_cases j <;> first | rfl | exact opposite_twice a

omit [FlatShape] in
theorem index_comp (g h : G) (i : ChartIndex) :
    (i.shifted g.toAdd.1).shifted h.toAdd.1 = i.shifted (g*h).toAdd.1 := by
  cases i <;> simp only [ChartIndex.shifted,show (g*h).toAdd.1 = g.toAdd.1 + h.toAdd.1
    from rfl,map_add] <;> congr 1 <;> abel

theorem moved_comp (g h : G) (a : Site) :
    (a.moved g).moved h = a.moved (g*h) := by
  have e : ∀ a b : Site, a.index = b.index → a.arc = b.arc → a = b := by
    rintro ⟨i,m,u⟩ ⟨j,n,v⟩ k l
    cases k
    cases l
    rfl
  exact e _ _ (index_comp g h _) (arc_comp g h _)

end Ricci5.ProductAtlas
