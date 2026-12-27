import Ricci5.KummerJetOperator
import Ricci5.KummerJetProduct
import Ricci5.KummerJetHolder
import Ricci5.KummerForwardLocal

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Perturbing the rough Laplacian on a fixed chart. The difference
of the coefficient rows acts on a single jet. The resulting bound
is homogeneous in the size of the covector, including at zero. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice

variable {v : E → E} {o : E} {s α B ε : ℝ} {m n : MetricField}

/-- The two lower derivatives are Lipschitz on the ball of diameter
at most two. The full jet thus has Hölder constant at most twice B. -/
theorem OnBall.fullJet_holder_bound (h : OnBall v o s α B)
    (hs : 0 < s) (hs' : s ≤ 1) (ha : 0 < α) (hb : α < 1) :
    (∀ x ∈ closedBall o s, ‖fullJet v x‖ ≤ 2*B) ∧
    ∀ x ∈ closedBall o s, ∀ y ∈ closedBall o s,
      ‖fullJet v x - fullJet v y‖ ≤ 2*B * dist x y ^ α := by
  have hn : 0 ≤ B := (norm_nonneg _).trans (h.value o (mem_closedBall_self hs.le))
  have b : B ≤ 2*B := by linarith
  refine ⟨fun x hx => (max_le (h.value x hx) (max_le (h.grad x hx) (h.second x hx))).trans b,?_⟩
  intro x hx y hy
  have scale : B * ‖x-y‖ ≤ 2*B * dist x y ^ α := by
    rw [← dist_eq_norm]
    by_cases small : dist x y ≤ 1
    · have d : dist x y ≤ dist x y ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg small ha.le hb.le
      exact mul_le_mul b d dist_nonneg (hn.trans b)
    have d : dist x y ≤ 2 := by
      linarith [dist_triangle_right x y o,mem_closedBall.mp hx,mem_closedBall.mp hy]
    rw [mul_comm 2 B]
    exact (mul_le_mul_of_nonneg_left d hn).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_of_not_ge small) ha.le))
  have f := (convex_closedBall o s).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h.reg z hz).differentiableAt (by norm_num)) h.grad hy hx
  have d := (convex_closedBall o s).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((h.reg z hz).fderiv_right (m:=1) (by norm_num)).differentiableAt
      (by norm_num)) h.second hy hx
  have dd := (h.osc x hx y hy).trans
    (mul_le_mul_of_nonneg_right b (Real.rpow_nonneg dist_nonneg _))
  rw [dist_eq_norm (fderiv ℝ (fderiv ℝ v) x)] at dd
  exact max_le (f.trans scale) (max_le (d.trans scale) dd)

set_option synthInstance.maxSize 4096
local instance diffJet1 : NormedAddCommGroup FullJet := inferInstance
local instance diffJet2 : NormedSpace ℝ FullJet := inferInstance
local instance diffJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance diffJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 1000000 in
theorem OnBall.rough_difference_box (h : OnBall v o s α B)
    (hs : 0 < s) (hs' : s ≤ 1) (ha : 0 < α) (hb : α < 1)
    (hm : ∀ x ∈ closedBall o s, RegularAt m x) (hn : ∀ x ∈ closedBall o s, RegularAt n x)
    (j : I) (he : 0 ≤ ε)
    (a0 : ∀ x ∈ closedBall o s, ‖roughCLM m 1 j x - roughCLM n 1 j x‖ ≤ ε)
    (a1 : ∀ x ∈ closedBall o s, ∀ y ∈ closedBall o s,
      ‖(roughCLM m 1 j x - roughCLM n 1 j x) - (roughCLM m 1 j y - roughCLM n 1 j y)‖ ≤
        ε * dist x y ^ α) :
    Box (closedBall o s) s α (fun x => roughOne m v x j - roughOne n v x j) (4*ε*B) := by
  obtain ⟨g0,g1⟩ := h.fullJet_holder_bound hs hs' ha hb
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.value o (mem_closedBall_self hs.le))
  have b := jet_product (Z:=FullJet) (a:=fun x => roughCLM m 1 j x - roughCLM n 1 j x)
    (g:=fullJet v) (M:=2*B) hs hs' ha (by positivity) he a0 a1 g0 g1
  rw [show 4*ε*B = 2*ε*(2*B) by ring]
  apply b.of_eqOn
  intro x hx
  simp only [sub_apply,roughCLM_apply (hm x hx) (h.reg x hx),
    roughCLM_apply (hn x hx) (h.reg x hx),one_mul]

end Ricci5.Kummer.Schauder.SecondOrder
