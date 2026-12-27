import Ricci5.KummerA5Crossings

/-! # There are no missing or repeated roots on a bounded rescaled interval -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c x : ℝ}

theorem compact_eventual {α β : Type} [TopologicalSpace α] {S : Set α} (a : IsCompact S)
    {l : Filter β} {P : β → α → Prop}
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ᶠ r in l, ∀ y ∈ U, P r y) :
    ∀ᶠ r in l, ∀ x ∈ S, P r x := by
  apply a.induction_on (p:=fun T => ∀ᶠ r in l, ∀ x ∈ T, P r x)
  · simp
  · exact fun _ _ d e => e.mono fun _ t _ u => t _ (d u)
  · intro U V i j
    filter_upwards [i,j] with y u v x m
    exact m.elim (u x) (v x)
  intro x m
  obtain ⟨U,d,k⟩ := h x m
  exact ⟨U,mem_nhdsWithin_of_mem_nhds d,k⟩

theorem segment_nhds {d : ℝ} (x : ℝ) (t : 0 < d) : segment x d ∈ 𝓝 x :=
  Icc_mem_nhds (by linarith) (by linarith)

theorem exhaust (a : b.atEvent c) (p : Params) (D M : ℝ) :
    ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ Icc (-D) D, ∀ e : Errors p b, ‖e‖ ≤ M →
      chartFn e c r y = 0 → ∃ z ∈ rootsH p.a p.n, y = track e c z r := by
  apply compact_eventual isCompact_Icc
  intro x _
  by_cases l : x ∈ rootsH p.a p.n
  · obtain ⟨d,m,v,_,k,h⟩ := stable_view a l M
    refine ⟨_,segment_nhds x v,?_⟩
    filter_upwards [h d v le_rfl] with r f y i e u g
    exact ⟨x,l,((f e u).1.track_spec k).2.2 y i |>.mp g⟩
  have v : model p b c 0 0 1 x ≠ 0 := by
    rw [model_H,Params.d_zero]
    exact mul_ne_zero (a.nonzero _) (mt mem_rootsH.mpr l)
  obtain ⟨d,t,_,h⟩ := compact_approach p a 0 0 (by decide) x M (abs_pos.mpr v)
  refine ⟨_,segment_nhds x t,?_⟩
  filter_upwards [h] with r f y i e u g
  have m := f e u y i
  unfold chartFn at g
  rw [g,zero_sub,abs_neg] at m; exact (lt_irrefl _ m).elim

theorem track_distinct (a : b.atEvent c) (p : Params) (M : ℝ) :
    ∀ᶠ r in 𝓝[>] 0, ∀ e : Errors p b, ‖e‖ ≤ M →
      Set.InjOn (fun x => track e c x r) (rootsH p.a p.n) := by
  have l : ∀ᶠ r in 𝓝[>] 0, ∀ x ∈ rootsH p.a p.n, ∀ y ∈ rootsH p.a p.n,
      ∀ e : Errors p b, ‖e‖ ≤ M → track e c x r = track e c y r → x = y := by
    rw [Finset.eventually_all]
    intro x h
    rw [Finset.eventually_all]
    intro y k
    by_cases t : x = y
    · exact Eventually.of_forall fun _ _ _ _ => t
    have d := half_pos (abs_pos.mpr (sub_ne_zero.mpr t))
    filter_upwards [track_close a h M d,track_close a k M d] with r u v e w f
    have i := (u e w).1
    have j := (v e w).1
    rw [←f] at j
    rw [abs_sub_comm] at i
    linarith [abs_sub_le x (track e c x r) y]
  exact l.mono fun _ s e k _ j _ t => s _ j _ t e k

theorem roots_found (a : b.atEvent c) (p : Params) (M : ℝ) :
    ∀ᶠ r in 𝓝[>] 0, ∀ z ∈ rootsH p.a p.n, ∀ e : Errors p b, ‖e‖ ≤ M →
      |track e c z r-z| < 1 ∧ chartFn e c r (track e c z r) = 0 :=
  (Finset.eventually_all _).mpr fun _ m => track_close a m M zero_lt_one

end Ricci5.Kummer.Terminal
