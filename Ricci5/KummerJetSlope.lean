import Ricci5.KummerRoughDifferenceBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A coefficient slope error controls the corresponding rough Laplacian
error on a fixed full jet. Two such errors cancel their common linear term. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice

variable {v : E → E} {o : E} {s α B ε : ℝ} {m n : MetricField}

theorem Box.sub_common {S : Set E} {t M N : ℝ} {f g d : E → ℝ}
    (h : Box S t α (fun x => f x - d x) M) (k : Box S t α (fun x => g x - d x) N)
    (ht : 0 ≤ t) : Box S t α (fun x => f x - g x) (M+N) := by
  simpa only [sub_sub_sub_cancel_right] using h.sub k ht

set_option synthInstance.maxSize 4096
local instance slopeJet1 : NormedAddCommGroup FullJet := inferInstance
local instance slopeJet2 : NormedSpace ℝ FullJet := inferInstance
local instance slopeJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance slopeJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 1000000 in
theorem OnBall.rough_slope_box (h : OnBall v o s α B)
    (hs : 0 < s) (hs' : s ≤ 1) (ha : 0 < α) (hb : α < 1)
    (hm : ∀ x ∈ closedBall o s, RegularAt m x) (hn : ∀ x ∈ closedBall o s, RegularAt n x)
    (j : I) (c : ℝ) (d : E → FullJet →L[ℝ] ℝ) (he : 0 ≤ ε)
    (a0 : ∀ x ∈ closedBall o s, ‖c • (roughCLM m 1 j x - roughCLM n 1 j x) - d x‖ ≤ ε)
    (a1 : ∀ x ∈ closedBall o s, ∀ y ∈ closedBall o s,
      ‖(c • (roughCLM m 1 j x - roughCLM n 1 j x) - d x) -
        (c • (roughCLM m 1 j y - roughCLM n 1 j y) - d y)‖ ≤
        ε * dist x y ^ α) :
    Box (closedBall o s) s α (fun x => c * (roughOne m v x j - roughOne n v x j) -
      d x (fullJet v x)) (4*ε*B) := by
  obtain ⟨g0,g1⟩ := h.fullJet_holder_bound hs hs' ha hb
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.value o (mem_closedBall_self hs.le))
  have b := jet_product (Z:=FullJet)
    (a:=fun x => c • (roughCLM m 1 j x - roughCLM n 1 j x) - d x)
    (g:=fullJet v) (M:=2*B) hs hs' ha (by positivity) he a0 a1 g0 g1
  rw [show 4*ε*B = 2*ε*(2*B) by ring]
  apply b.of_eqOn
  intro x hx
  simp only [sub_apply,smul_apply,smul_eq_mul,roughCLM_apply (hm x hx) (h.reg x hx),
    roughCLM_apply (hn x hx) (h.reg x hx),one_mul]

end Ricci5.Kummer.Schauder.SecondOrder
