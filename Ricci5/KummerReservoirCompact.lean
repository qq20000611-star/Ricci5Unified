import Ricci5.KummerReservoirTail

/-! # Product compactness from coordinatewise bounds at possibly different truncations -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reservoir

open Cylinder Metric
variable {I A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  {l : Filter I} {S : I → Set (A → V)} {X : A → V} {p : Ultrafilter I} {u : I → A → V}

def Tight (l : Filter I) (S : I → Set (A → V)) :=
  ∀ a, ∃ M : ℝ, ∀ᶠ i in l, ∀ y ∈ S i, ‖y a‖ ≤ M

theorem Tight.compact (b : Tight l S) : IsCompact (pool l S) := by
  choose M h using b
  have k := isCompact_univ_pi (fun a => isCompact_closedBall (0:V) (M a))
  refine k.of_isClosed_subset closed fun x u a _ => ?_
  exact holds u (LinearMap.proj a) (continuous_apply a) isClosed_closedBall
    (convex_closedBall _ _) ((h a).mono fun _ m y w => mem_closedBall_zero_iff.mpr (m y w))

theorem Tight.limit (b : Tight l S) (a : ↑p ≤ l) (c : ∀ᶠ i in p, u i ∈ S i) :
    ∃ x ∈ pool l S, Tendsto u p (𝓝 x) := by
  have g (x : A) : ∃ z, Tendsto (fun i => u i x) p (𝓝 z) := by
    obtain ⟨M,h⟩ := b x
    have e : ∀ᶠ i in p, u i x ∈ closedBall (0:V) M := by
      filter_upwards [c,h.filter_mono a] with i m n using mem_closedBall_zero_iff.mpr (n _ m)
    obtain ⟨z,_,t⟩ := ultra_compact (u:=fun i => u i x) (isCompact_closedBall _ _) e
    exact ⟨z,t⟩
  choose y t using g
  have w : Tendsto u p (𝓝 y) := tendsto_pi_nhds.mpr t
  exact ⟨y,captures a w c,w⟩

theorem Tight.choose [l.NeBot] (b : Tight l S) {P : I → (A → V) → Prop}
    (h : ∀ᶠ i in l, ∃ y ∈ S i, P i y) :
    ∃ u : I → A → V, ∃ x ∈ pool l S, ∃ p : Ultrafilter I,
      ↑p ≤ l ∧ Tendsto u p (𝓝 x) ∧ ∀ᶠ i in p, u i ∈ S i ∧ P i (u i) := by
  classical
  let u (i : I) := if w : ∃ y ∈ S i, P i y then w.choose else 0
  let p := Ultrafilter.of l
  have d : (p : Filter I) ≤ l := Ultrafilter.of_le _
  have c : ∀ᶠ i in p, u i ∈ S i ∧ P i (u i) := by
    filter_upwards [h.filter_mono d] with i n
    rw [show u i = n.choose from dite_eq_left n]
    exact n.choose_spec
  obtain ⟨x,m,t⟩ := b.limit d (c.mono fun _ q => q.1)
  exact ⟨u,x,m,p,d,t,c⟩

end Ricci5.Reservoir
