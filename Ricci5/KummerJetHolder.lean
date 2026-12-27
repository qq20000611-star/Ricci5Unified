import Ricci5.KummerClassicalJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The three entries of the classical jet share one Hölder bound.
Convexity gives Lipschitz control of the two lower order entries. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder.SecondOrder

variable {o : E} {R α B : ℝ} {v : E → E}

theorem OnBall.fullJet_continuous (h : OnBall v o R α B) :
    ContinuousOn (fullJet v) (closedBall o R) := by
  intro x hx
  have d := (h.reg x hx).fderiv_right (m:=1) (by norm_num)
  have dd := d.fderiv_right (m:=0) (by norm_num)
  exact ((h.reg x hx).continuousAt.prodMk
    (d.continuousAt.prodMk dd.continuousAt)).continuousWithinAt

theorem OnBall.fullJet_holder (h : OnBall v o R α B) (ha : 0 < α) (hb : α < 1)
    (hr : 0 < R) (hr' : R ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ (∀ x ∈ closedBall o R, ‖fullJet v x‖ ≤ M) ∧
      ∀ x ∈ closedBall o R, ∀ y ∈ closedBall o R,
        ‖fullJet v x - fullJet v y‖ ≤ M * dist x y ^ α := by
  have hn : 0 ≤ B := (norm_nonneg _).trans (h.value o (mem_closedBall_self hr.le))
  have b : B ≤ 2*B+1 := by linarith
  refine ⟨2*B+1,by positivity,fun x hx => ?_,?_⟩
  · exact (max_le (h.value x hx) (max_le (h.grad x hx) (h.second x hx))).trans b
  intro x hx y hy
  have scale : B * ‖x-y‖ ≤ (2*B+1) * dist x y ^ α := by
    rw [← dist_eq_norm]
    by_cases small : dist x y ≤ 1
    · have d : dist x y ≤ dist x y ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg small ha.le hb.le
      exact mul_le_mul b d dist_nonneg (by positivity)
    have d : dist x y ≤ 2 := by
      have a := (mem_closedBall.mp hx).trans hr'
      have c := (mem_closedBall.mp hy).trans hr'
      linarith [dist_triangle_right x y o]
    exact (mul_le_mul_of_nonneg_left d hn).trans
      ((show B*2 ≤ 2*B+1 by linarith).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_of_not_ge small) ha.le)))
  have f := (convex_closedBall o R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h.reg z hz).differentiableAt (by norm_num)) h.grad hy hx
  have d := (convex_closedBall o R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((h.reg z hz).fderiv_right (m:=1) (by norm_num)).differentiableAt
      (by norm_num)) h.second hy hx
  have dd := (h.osc x hx y hy).trans
    (mul_le_mul_of_nonneg_right b (Real.rpow_nonneg dist_nonneg _))
  rw [dist_eq_norm (fderiv ℝ (fderiv ℝ v) x)] at dd
  exact max_le (f.trans scale) (max_le (d.trans scale) dd)

end Ricci5.Kummer.Schauder.SecondOrder
