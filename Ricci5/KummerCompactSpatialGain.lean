import Ricci5.KummerCompactClassical
import Ricci5.KummerSpatialForcing

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Common third-derivative estimates without the smallness condition
on the principal coefficients or an a priori normalized frame. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice Spatial
set_option synthInstance.maxSize 8192
local instance compactGainJet1 : NormedAddCommGroup FullJet := inferInstance
local instance compactGainJet2 : NormedSpace ℝ FullJet := inferInstance
local instance compactGainJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance compactGainJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 2900000 in
theorem compact_spatial_gain {S : Set E} {K : Set Square} (cs : IsCompact S)
    (ck : IsCompact K) (pos : ∀ A ∈ K, A.PosDef) {R α : ℝ}
    (hr : 0 < R) (one : R ≤ 1) (ha : 0 < α) (hb : α < 1) (B J M L : ℝ) :
    ∃ s C : ℝ, 0 < s ∧ s < R ∧ 0 < C ∧ ∀ o ∈ S, ∀ (m : MetricField) (u : E → E),
      (∀ x ∈ closedBall o R, m x ∈ K) → OnBall u o R α B →
      (∀ x ∈ closedBall o R, RegularAt m x) →
      (∀ x ∈ closedBall o R, ∀ i k, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => m y i k) x) →
      (∀ j, DerivativeBound (roughCLM m 1 j) o R α M) →
      (∀ j, DerivativeBound (fun x => roughOne m u x j) o R α J) →
      ConnectionBounds m 1 (closedBall o R) R α L →
      ContDiffOn ℝ 3 u (ball o s) ∧ ∀ v : E, ‖v‖ ≤ 1 → ∀ q : ℝ, q < s →
        OnBall (fun x => fderiv ℝ u x v) o q α C := by
  obtain ⟨a,C,ap,cp,est⟩ := compact_classical cs ck pos (half_pos hr) ha hb B
    (J + 2 * M * (2 * B)) L
  let s := min a (R/2)
  have hs : 0 < s := lt_min ap (half_pos hr)
  have lt : s < R := (min_le_right _ _).trans_lt (half_lt_self hr)
  refine ⟨s,C,hs,lt,cp,?_⟩
  intro o ho m u mem h reg sm row rhs conn
  obtain ⟨N,steps⟩ := inc_steps (half_lt_self hr)
  have sub : closedBall o (R/2) ⊆ closedBall o R := closedBall_subset_closedBall (half_le_self hr.le)
  have diff (x) (hx : x ∈ ball o s) : DifferentiableAt ℝ u x :=
    (h.reg x (closedBall_subset_closedBall lt.le (ball_subset_closedBall hx))).differentiableAt (by norm_num)
  have bound (v : E) (hv : ‖v‖ ≤ 1) (q : ℝ) (hq : q < s) :
      OnBall (fun x => fderiv ℝ u x v) o q α C := by
    refine OnBall.inc_limit ha diff N (fun n => ?_) hq
    obtain ⟨ht,ne⟩ := steps n
    apply OnBall.mono _ (closedBall_subset_closedBall (show s ≤ a from min_le_left _ _)) le_rfl
    refine est o ho m _ (fun x hx => mem x (sub hx)) ⟨⟨_,h.inc_finite hv ht⟩,
      h.inc_value hr hv ht ne,(fun x hx => reg x (sub hx)),(fun x hx => sm x (sub hx)),
      conn.restrict sub (half_pos hr).le (half_le_self hr.le) ha.le,?_⟩
    intro j
    exact h.inc_forcing (half_pos hr) one ha hb reg j (row j)
      (by simpa only [one_mul] using rhs j) hv ht ne
  refine ⟨gain_one (k:=2) isOpen_ball (fun x hx => (diff x hx).differentiableWithinAt) ?_,bound⟩
  intro v hv x hx
  obtain ⟨q,hq,le⟩ := exists_between (mem_ball.mp hx)
  exact ((bound v hv q le).reg x (mem_closedBall.mpr hq.le)).contDiffWithinAt

end Ricci5.Kummer.Schauder.SecondOrder
