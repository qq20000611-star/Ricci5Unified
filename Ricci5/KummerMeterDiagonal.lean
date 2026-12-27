import Ricci5.KummerMeterCompact

/-! # Choice of a vanishing bound along an ultrafilter -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meter

variable {I : Type*} {p : Filter I} {u : I → ℝ}
theorem diagonal (s : Tendsto u p (𝓝[>] 0)) (P : I → ℝ → Prop)
    (h : ∀ r > 0, ∀ᶠ i in p, P i r) :
    ∃ d : I → ℝ, Tendsto d p (𝓝 0) ∧ ∀ᶠ i in p, 0 < d i ∧ P i (d i) := by
  classical
  let S (i : I) := {r : ℝ | 0 < r ∧ P i r}
  have a (i : I) : BddBelow (S i) := ⟨0,fun _ m => m.1.le⟩
  have b : ∀ᶠ i in p, (S i).Nonempty := (h _ one_pos).mono fun i m => ⟨1,one_pos,m⟩
  have y : Tendsto (fun i => sInf (S i)) p (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun r v => b.mono fun i j =>
      v.trans_le (le_csInf j fun _ m => m.1.le),fun r v => ?_⟩
    filter_upwards [h _ (half_pos v)] with i m
    exact (csInf_le (a i) (show r/2 ∈ S i from ⟨half_pos v,m⟩)).trans_lt (half_lt_self v)
  have j : ∀ᶠ i in p, ∃ r ∈ S i, r < sInf (S i) + u i := by
    filter_upwards [b,s.eventually self_mem_nhdsWithin] with i m t
    exact exists_lt_of_csInf_lt m (lt_add_of_pos_right _ t)
  let d (i : I) := if g : ∃ r ∈ S i, r < sInf (S i) + u i then g.choose else 0
  have g : ∀ᶠ i in p, d i ∈ S i ∧ d i < sInf (S i) + u i := by
    filter_upwards [j] with i m
    simp only [d,dite_eq_left m]
    exact m.choose_spec
  have k := y.add (tendsto_nhds_of_tendsto_nhdsWithin s)
  rw [zero_add] at k
  exact ⟨d,squeeze_zero' (g.mono fun _ m => m.1.1.le) (g.mono fun _ m => m.2.le) k,
    g.mono fun _ m => m.1⟩

end Ricci5.Meter
