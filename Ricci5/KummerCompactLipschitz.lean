import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! A common Lipschitz estimate near a compact set. The second point
may lie outside the compact set. -/
open Set Metric Topology
namespace Ricci5.Kummer.RealGeometry

theorem compact_lip_near {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set X} (hk : IsCompact K)
    {f : X → Y} (sm : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ ∀ x ∈ K, ∀ z : X, ‖x-z‖ < d →
      ‖f x - f z‖ ≤ M*‖x-z‖ := by
  classical
  choose C U hu lip using fun x : K => (sm x.val x.property).exists_lipschitzOnWith
  have cover : K ⊆ ⋃ i : K, interior (U i) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hu ⟨x,hx⟩)⟩
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover _ (fun _ => isOpen_interior) cover
  have sub : K ⊆ ⋃ i : s, interior (U i.val) := by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩
  obtain ⟨d,hd,close⟩ := lebesgue_number_lemma_of_metric hk (fun _ => isOpen_interior) sub
  let M := ∑ i ∈ s, (C i : ℝ)
  have hn : 0 ≤ M := Finset.sum_nonneg (fun i _ => (C i).coe_nonneg)
  refine ⟨d,M+1,hd,add_pos_of_nonneg_of_pos hn one_pos,?_⟩
  intro x hx z hz
  obtain ⟨i,ins⟩ := close x hx
  have xU : x ∈ U i.val := interior_subset (ins (mem_ball_self hd))
  have zU : z ∈ U i.val := interior_subset (ins (mem_ball.mpr (by rwa [dist_comm,dist_eq_norm])))
  have le : (C i.val : ℝ) ≤ M := Finset.single_le_sum (fun j _ => (C j).coe_nonneg) i.property
  rw [← dist_eq_norm,← dist_eq_norm]
  exact ((lip i.val).dist_le_mul x xU z zU).trans
    (mul_le_mul_of_nonneg_right (le.trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg)

end Ricci5.Kummer.RealGeometry

