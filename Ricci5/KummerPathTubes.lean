import Ricci5.KummerPathGlue
import Mathlib.Analysis.LocallyConvex.WithSeminorms

noncomputable section
open Function Set Filter Topology
namespace Ricci5.Kummer.PathLift
open Path.Homotopic.Quotient
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {o : Y}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [PathConnectedSpace Y]

theorem on_convex (o : Y) {f : E → Y} {U : Set E} (hc : ContinuousOn f U)
    (ho : IsOpen U) (cv : Convex ℝ U) : ∃ s : E → Sheet o, Lifts f s U := by
  rcases U.eq_empty_or_nonempty with e|ne
  · subst U;exact ⟨fun _ => constant o,fun _ hx => hx.elim⟩
  let := cv.contractibleSpace ne
  exact on_domain o hc ho (SimplyConnectedSpace.ofContractible _)

/-- A common transverse slice aligns the choices on all the cylinders. -/
theorem tubes (o : Y) {S T A : Set E} {f : E → Y} (hc : ContinuousOn f S)
    (ot : IsOpen T) (ct : Convex ℝ T) (st : T ⊆ S)
    (U : A → Set E) (op : ∀ i, IsOpen (U i)) (cv : ∀ i, Convex ℝ (U i))
    (inc : ∀ i, U i ⊆ S) (inside : ∀ i, U i ⊆ A) (own : ∀ i, i.val ∈ U i)
    (hit : ∀ i j, (U i ∩ U j).Nonempty → (U i ∩ U j ∩ T).Nonempty) :
    ∃ s : E → Sheet o, Lifts f s A := by
  classical
  obtain ⟨g,hg⟩ := on_convex o (hc.mono st) ot ct
  choose s hs using fun i => on_convex o (hc.mono (inc i)) (op i) (cv i)
  choose r hr eq using fun i => hg.align (hs i) (ct.inter (cv i)).isPreconnected
  have agree (i j : A) (x) (hx : x ∈ U i ∩ U j) : r i x = r j x := by
    obtain ⟨z,⟨hi,hj⟩,ht⟩ := hit i j ⟨x,hx⟩
    exact (hr i).unique (hr j) ((cv i).inter (cv j)).isPreconnected (x:=z)
      ⟨hi,hj⟩ ((eq i ⟨ht,hi⟩).symm.trans (eq j ⟨ht,hj⟩)) hx
  let H (x : E) := if h : x ∈ A then r ⟨x,h⟩ x else constant o
  refine ⟨H,?_⟩
  intro x hx
  let i : A := ⟨x,hx⟩
  apply (hr i).local_congr (own i) EventuallyEq.rfl
  filter_upwards [(op i).mem_nhds (own i)] with z hz
  have h := inside i hz
  unfold H
  rw [dite_eq_left h]
  exact agree i _ z ⟨hz,own _⟩

end Ricci5.Kummer.PathLift
