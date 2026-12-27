import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! Continuation of a chart along a segment. Closed sublevel sets keep
the path away from poles, even if the original chart domain is open. -/
open Set Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry

theorem local_confinement {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {U : Set X}
    {x : X} {r B M : ℝ} (hu : IsOpen U) (hc : ContinuousOn F U) (hx : x ∈ U)
    (hb : ‖F x‖ < B) (hm : 0 ≤ M) (hr : 0 < r) (small : ‖F x‖ + M*r < B)
    (closed : IsClosed {z | z ∈ U ∧ ‖F z‖ ≤ B})
    (hd : ∀ z ∈ ball x r, z ∈ U → ‖F z‖ < B →
      DifferentiableAt ℝ F z ∧ ‖fderiv ℝ F z‖ ≤ M) :
    ∀ z ∈ ball x r, z ∈ U ∧ ‖F z‖ < B := by
  intro z hz
  let P : ℝ → X := fun t => x + t • (z - x)
  have cp : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
  have p0 : P 0 = x := by simp [P]
  have p1 : P 1 = z := by simp [P]
  let A : Set ℝ := {t | P t ∈ U ∧ ‖F (P t)‖ ≤ B}
  let K : ℝ → ℝ := fun t => ‖F x‖ + M * (t * ‖z-x‖)
  let S : Set ℝ := A ∩ {t | ‖F (P t)‖ ≤ K t}
  have ca : IsClosed A := closed.preimage cp
  have ck : Continuous K := by unfold K; fun_prop
  have cs : IsClosed S := by
    have cf : ContinuousOn (F ∘ P) A := hc.comp cp.continuousOn (fun _ h => h.1)
    have pair := cf.norm.prodMk ck.continuousOn
    exact pair.preimage_isClosed_of_isClosed ca OrderClosedTopology.isClosed_le'
  have start : (0:ℝ) ∈ S := by
    change (P 0 ∈ U ∧ ‖F (P 0)‖ ≤ B) ∧ ‖F (P 0)‖ ≤ K 0
    rw [p0]
    exact ⟨⟨hx,hb.le⟩,by simp [K]⟩
  have inside (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : P t ∈ ball x r ∧ K t < B := by
    have le : t * ‖z-x‖ < r := (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      (by rwa [← dist_eq_norm,← mem_ball])
    constructor
    · by_cases h : t = 0
      · rw [h,p0]; exact mem_ball_self hr
      rw [mem_ball,dist_eq_norm,show P t - x = t • (z-x) by simp [P],
        norm_smul,Real.norm_of_nonneg ht.1]
      exact le
    · exact (add_le_add_right (mul_le_mul_of_nonneg_left le.le hm) _).trans_lt small
  have all : Icc (0:ℝ) 1 ⊆ S := by
    apply (cs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin start
    rintro t ⟨ht,ht0,ht1⟩
    obtain ⟨pt,kt⟩ := inside t ⟨ht0,ht1.le⟩
    have ft : ‖F (P t)‖ < B := ht.2.trans_lt kt
    have cont : ContinuousAt F (P t) := hc.continuousAt (hu.mem_nhds ht.1.1)
    have near : ∀ᶠ w in 𝓝 (P t), w ∈ ball x r ∧ w ∈ U ∧ ‖F w‖ < B :=
      (isOpen_ball.eventually_mem pt).and ((hu.eventually_mem ht.1.1).and
        (cont.norm.eventually (gt_mem_nhds ft)))
    obtain ⟨ρ,hρ,sub⟩ := Metric.mem_nhds_iff.mp near
    have localD (w : X) (hw : w ∈ ball (P t) ρ) :=
      hd w (sub hw).1 (sub hw).2.1 (sub hw).2.2
    have around : ∀ᶠ u in 𝓝[>] t, P u ∈ ball (P t) ρ :=
      (cp.continuousWithinAt (x:=t) (s:=Ioi t)) (ball_mem_nhds _ hρ)
    filter_upwards [around,self_mem_nhdsWithin] with u hpu htu
    have inc := (convex_ball (P t) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (localD w hw).1) (fun w hw => (localD w hw).2) (mem_ball_self hρ) hpu
    have step : P u - P t = (u-t) • (z-x) := by simp [P,sub_smul]
    rw [step,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt htu))] at inc
    have bound : ‖F (P t)‖ ≤ K t := ht.2
    refine ⟨⟨(sub hpu).2.1,(sub hpu).2.2.le⟩,?_⟩
    calc
      ‖F (P u)‖ ≤ ‖F (P u) - F (P t)‖ + ‖F (P t)‖ := norm_le_norm_sub_add _ _
      _ ≤ M * ((u-t)*‖z-x‖) + K t := add_le_add inc bound
      _ = K u := by unfold K; ring
  have done := all (right_mem_Icc.mpr zero_le_one)
  rw [← p1]
  exact ⟨done.1.1,done.2.trans_lt (inside 1 (right_mem_Icc.mpr zero_le_one)).2⟩

end Ricci5.Kummer.RealGeometry

