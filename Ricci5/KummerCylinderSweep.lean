import Ricci5.KummerCylinderPair

/-! # Selection in a varying family of windows and on a fixed compact carrier -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {J : Type*} {q : I → Coeff J} {u : J → I → Field}

variable {p : Ultrafilter I} {Q : Coeff J} {L : J → Field}

theorem ultra_all {A : I → Type*} [∀ i, Nonempty (A i)] {R : ∀ i, A i → Prop}
    (h : ∀ x : ∀ i, A i, ∀ᶠ i in p, R i (x i)) : ∀ᶠ i in p, ∀ a, R i a := by
  classical
  by_contra b
  have c : ∀ᶠ i in p, ¬ ∀ a, R i a := Ultrafilter.eventually_not.mpr b
  let x (i) := if e : ∃ a, ¬ R i a then Classical.choose e else Classical.arbitrary (A i)
  obtain ⟨i,u,j⟩ := (c.and (h x)).exists
  have e := not_forall.mp u
  rw [show x i = Classical.choose e by simp only [x,dite_eq_left e]] at j
  exact Classical.choose_spec e j

theorem sweep {X : Type*} [TopologicalSpace X] {S : Set X} {R : I → X → Prop}
    (a : IsCompact S) (b : ∀ x : I → X, ∀ y ∈ S, Tendsto x p (𝓝 y) →
      (∀ᶠ i in p, x i ∈ S) → ∀ᶠ i in p, R i (x i)) :
    ∀ᶠ i in p, ∀ y ∈ S, R i y := by
  rcases S.eq_empty_or_nonempty with e|e
  · simp [e]
  have : Nonempty S := e.to_subtype
  suffices t : ∀ᶠ i in p, ∀ y : S, R i y from t.mono fun _ k y m => k ⟨y,m⟩
  refine ultra_all (A:=fun _ => S) (R:=fun i x => R i x) (fun x => ?_)
  have t : ∀ᶠ i in p, (x i).val ∈ S := Eventually.of_forall fun i => (x i).property
  obtain ⟨y,m,u⟩ := ultra_compact a t
  exact b _ y m u t

theorem Vanishing.sample (a : Vanishing l T α f z) (v : 0 < ε)
    {x : I → Y} (h : Tendsto x l (𝓝[slab T] z)) :
    ∀ᶠ i in l, ∀ w, degree w ≤ 2 → |tower T (f i) w (x i)| ≤ ε := by
  obtain ⟨D,d,u⟩ := a _ v
  filter_upwards [u,h.eventually d] with i q m w e using q.sup w e _ m

end Ricci5.Cylinder
