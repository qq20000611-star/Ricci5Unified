import Ricci5.KummerJetApproximation
import Ricci5.KummerJetOperator
import Ricci5.KummerJetLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Interior Schauder estimate for classical covectors. We assume
finiteness of the original Hölder norm without using its size in
the output constant. No differentiability of the forcing is needed. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice
set_option synthInstance.maxSize 4096
local instance interiorJet1 : NormedAddCommGroup FullJet := inferInstance
local instance interiorJet2 : NormedSpace ℝ FullJet := inferInstance
local instance interiorJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance interiorJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

variable {o : E} {s R α B ε K δ η U J L r : ℝ} {v : E → E} {m : MetricField}

private theorem change_row {S : Set E} {f g : E → ℝ} (h : Box S R α f J)
    (e : ∀ x ∈ S, f x = g x) : Box S R α g J := by
  refine ⟨h.nonneg,fun x hx => ?_,fun x hx y hy => ?_⟩
  · rw [← e x hx]
    exact h.sup x hx
  · rw [← e x hx,← e y hy]
    exact h.osc x hx y hy

theorem OnBall.smooth_rough (h : OnBall v o R α B)
    (hs : 0 < s) (hR : s < R) (hr : R ≤ 1) (ha : 0 < α) (hb : α < 1)
    (hu : ∀ x ∈ closedBall o R, ‖v x‖ ≤ U)
    (reg : ∀ x ∈ closedBall o R, RegularAt m x)
    (sm : ∀ x ∈ closedBall o R, ∀ i k, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => m y i k) x)
    (H : ∀ j, Box (closedBall o R) R α (fun x => r * roughOne m v x j) J)
    (e : ℝ) (he : 0 < e) (a : ℝ) (ha' : 0 < a) :
    ∃ w : E → E, ContDiff ℝ (⊤ : ℕ∞) w ∧
      (∀ x ∈ closedBall o s, ‖w x‖ ≤ U) ∧
      (∀ j, Box (closedBall o s) s α (fun x => r * roughOne m w x j) (J + e)) ∧
      ∀ x ∈ closedBall o s, ‖fullJet w x - fullJet v x‖ ≤ a := by
  obtain ⟨w,hw,sup,b,lim⟩ := h.approximate_rows hs hR hr ha hb hu (A:=roughCLM m r)
    (fun j x hx => roughCLM_c1 (sm x hx) (reg _ hx).at_point.det_pos.ne' r j)
    (fun j => change_row (H j) (fun x hx => (roughCLM_apply (reg _ hx) (h.reg _ hx) r j).symm))
    e he a ha'
  refine ⟨w,hw,sup,fun j => change_row (b j) ?_,lim⟩
  intro x hx
  exact roughCLM_apply (reg _ (closedBall_subset_closedBall hR.le hx))
    (hw.contDiffAt.of_le (by simp)) r j

/-- On a smaller ball, the order-two Hölder constant is uniform
over all operators and solutions satisfying the stated bounds. -/
theorem Estimate.classical (e : Estimate α ε K δ η)
    (hs : 0 < s) (hs' : s ≤ 1) (hu : 0 ≤ U) (hj : 0 ≤ J)
    (small : 256 * loss L * s ≤ η) (o : E) :
    ∃ C : ℝ, ∀ {R B r : ℝ} {m : MetricField} {v : E → E},
      s < R → R ≤ 1 → OnBall v o R α B →
      (∀ x ∈ closedBall o R, ‖v x‖ ≤ U) →
      (∀ x ∈ closedBall o R, RegularAt m x) →
      (∀ x ∈ closedBall o R, ∀ i k, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => m y i k) x) →
      (∀ j, Box (closedBall o R) R α (fun x => r * roughOne m v x j) J) →
      ConnectionBounds m r (closedBall o s) s α L →
      CoefficientBounds (variation m r) o s α ε →
      OnBall v o (s/6) α C := by
  obtain ⟨C,est⟩ := e.uniform hs hs' hu (add_nonneg hj zero_le_one) small o
  refine ⟨C,?_⟩
  intro R B r m v hR hr h sup reg sm H conn coeff
  have sub : closedBall o (s/6) ⊆ closedBall o s := closedBall_subset_closedBall (by linarith)
  have incl : closedBall o s ⊆ closedBall o R := closedBall_subset_closedBall hR.le
  apply OnBall.of_jet_approx (fun x hx => h.reg x (incl (sub hx)))
  intro a ha'
  obtain ⟨w,hw,b,f,lim⟩ := h.smooth_rough hs hR hr e.lo e.hi sup reg sm H 1 one_pos a ha'
  refine ⟨w,est m w r univ ?_ coeff,fun x hx => lim _ (sub hx)⟩
  refine ⟨⟨hs,hu,isOpen_univ,subset_univ _,?_,?_⟩,fun x hx => reg _ (incl hx),conn,f⟩
  · intro j
    exact (contDiff_pi.mp hw j).contDiffOn
  · intro j p hp
    exact (pi_norm_le_iff_of_nonneg hu).mp (b p hp) j

end Ricci5.Kummer.Schauder.SecondOrder
