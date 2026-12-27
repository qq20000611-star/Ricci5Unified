import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! A short path measured in the coordinates of a marked chart stays in
that chart. The speed bound is needed only while the path is in the
compact subchart. This provides an explicit buffer for chart changes. -/
noncomputable section
open Set Filter Metric Topology
namespace Ricci5.Kummer.Variational

theorem short_path_in_chart {M E : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (e : OpenPartialHomeomorph M E) {z : E} {r B : ℝ} (hB : 0≤B) (small : B<r)
    (domain : closedBall z r ⊆ e.target)
    {γ : ℝ → M} (continuous : ContinuousOn γ (Icc 0 1)) (initial : γ 0=e.symm z)
    {v : ℝ → E} (speed : ∀ t∈Icc (0:ℝ) 1, γ t∈e.symm '' closedBall z r →
      HasDerivWithinAt (fun t => e (γ t)) (v t) (Icc 0 1) t ∧ ‖v t‖≤B) :
    ∀ t∈Icc (0:ℝ) 1, γ t∈e.source ∧ ‖e (γ t)-z‖≤B*t := by
  let A := e.symm '' closedBall z r
  let I := Icc (0:ℝ) 1
  let S := γ ⁻¹' A
  have hr := hB.trans_lt small
  have h0 : z∈closedBall z r := mem_closedBall_self hr.le
  have compactA : IsCompact A := (isCompact_closedBall z r).image_of_continuousOn (e.symm.continuousOn.mono domain)
  have closed : IsClosed (S ∩ Icc 0 1) := by
    rw [inter_comm]
    exact continuous.preimage_isClosed_of_isClosed isClosed_Icc compactA.isClosed
  have start : 0∈S := ⟨z,h0,initial.symm⟩
  have origin : e (γ 0)=z := by rw [initial,e.right_inv (domain h0)]
  have bound {t : ℝ} (ht : t∈I) (past : Icc 0 t⊆S) : ‖e (γ t)-z‖≤B*t := by
    have sub : Icc 0 t⊆I := Icc_subset_Icc_right ht.2
    have d := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=t)
      (fun u (hu : u∈Icc 0 t) => ((speed u (sub hu) (past hu)).1.mono sub))
      (fun u (hu : u∈Ico 0 t) => (speed u (sub (Ico_subset_Icc_self hu)) (past (Ico_subset_Icc_self hu))).2)
      t (right_mem_Icc.mpr ht.1)
    simpa only [origin,sub_zero] using d
  have source {y : M} (hy : y∈A) : y∈e.source := by
    obtain ⟨u,hu,rfl⟩ := hy
    exact e.map_target (domain hu)
  have inChart : I⊆S := by
    apply closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset start
    intro t ht past
    have ti : t∈I := Ico_subset_Icc_self ht
    have yt : γ t∈e.source := source (past (right_mem_Icc.mpr ht.1))
    have close := (bound ti past).trans (mul_le_of_le_one_right hB ti.2)
    let O := e.source ∩ e ⁻¹' ball z r
    have openO : IsOpen O := e.isOpen_inter_preimage isOpen_ball
    have memO : γ t∈O := ⟨yt,show e (γ t)∈ball z r from mem_ball_iff_norm.mpr (close.trans_lt small)⟩
    have nh : γ ⁻¹' O∈𝓝[I] t := (continuous t ti).preimage_mem_nhdsWithin (openO.mem_nhds memO)
    have nh' : γ ⁻¹' O∈𝓝[>] t := nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ht) nh
    exact mem_of_superset nh' fun u hu => ⟨e (γ u),ball_subset_closedBall hu.2,e.left_inv hu.1⟩
  intro t ht
  exact ⟨source (inChart ht),bound ht (fun _ h => inChart (Icc_subset_Icc_right ht.2 h))⟩

end Ricci5.Kummer.Variational
