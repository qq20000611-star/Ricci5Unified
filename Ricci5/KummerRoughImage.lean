import Ricci5.KummerRoughDifferenceBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! From the size and Hölder oscillation of one coefficient row to
the corresponding bounds for the rough Laplacian of a covector. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice

set_option synthInstance.maxSize 4096
local instance imageJet1 : NormedAddCommGroup FullJet := inferInstance
local instance imageJet2 : NormedSpace ℝ FullJet := inferInstance
local instance imageJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance imageJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 1000000 in
theorem OnBall.rough_image_box {v : E → E} {o : E} {s α B M : ℝ} {m : MetricField}
    (h : OnBall v o s α B) (hs : 0 < s) (le : s ≤ 1) (ha : 0 < α) (hb : α < 1)
    (hm : ∀ x ∈ closedBall o s, RegularAt m x) (j : I) (hM : 0 ≤ M)
    (val : ∀ x ∈ closedBall o s, ‖roughCLM m 1 j x‖ ≤ M)
    (osc : ∀ x ∈ closedBall o s, ∀ y ∈ closedBall o s,
      ‖roughCLM m 1 j x - roughCLM m 1 j y‖ ≤ M * dist x y ^ α) :
    Box (closedBall o s) s α (fun x => roughOne m v x j) (4*M*B) := by
  obtain ⟨g0,g1⟩ := h.fullJet_holder_bound hs le ha hb
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.value o (mem_closedBall_self hs.le))
  have b := jet_product (Z:=FullJet) (a:=roughCLM m 1 j) (g:=fullJet v) (M:=2*B)
    hs le ha (by positivity) hM val osc g0 g1
  rw [show 4*M*B = 2*M*(2*B) by ring]
  apply b.of_eqOn
  intro x hx
  simp only [roughCLM_apply (hm x hx) (h.reg x hx), one_mul]

end Ricci5.Kummer.Schauder.SecondOrder

