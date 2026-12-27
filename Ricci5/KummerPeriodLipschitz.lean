import Ricci5.KummerPeriodBounds

/-! Operator norm estimates in the period chart. The frame has a
uniform inverse without any choice of eigenvectors. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.Operator
namespace Ricci5.PeriodMoments.KummerGraph
variable {B : Type*} [AddCommGroup B] [Module ℝ B]

variable {u v : Coeff} {d : ℝ}

theorem Small.product (h : Small u) (i j : Fin 3) : |u i*u j|≤1/64 := by
  rw [abs_mul]
  exact (mul_le_mul (h i) (h j) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem Small.near (h : Small u) : ‖(1 : PeriodMatrix)-frame u‖≤1/2 := by
  have b : ‖(1 : PeriodMatrix)-frame u‖≤3*(1/8) := by
    apply norm_le_three_of_entries (by norm_num)
    intro i j
    simp only [Matrix.sub_apply,frame,update,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,vecMulVec_apply,sub_add_cancel_left,neg_mul,neg_neg,abs_mul,
      abs_of_nonneg (weight_bounds u).1]
    have z := h.product i j
    rw [abs_mul] at z
    exact (mul_le_mul (weight_bounds u).2 z (by positivity) (by norm_num)).trans_eq (by norm_num)
  linarith

theorem Small.frame_inv_le (h : Small u) : ‖(frame u)⁻¹‖≤2 := by
  have p := inverse_near_scalar (frame u) (by norm_num : (0:ℝ)<1) le_rfl (by
    rw [one_smul]
    exact h.near)
  simpa only [div_one] using p.2

theorem Small.frame_le (h : Small u) : ‖frame u‖≤2 := by
  have p := norm_sub_le (1 : PeriodMatrix) (1-frame u)
  rw [sub_sub_cancel,norm_one] at p
  linarith [h.near]

theorem Change.frame_entry (p : Change u v d) (x : Small u) (y : Small v) (i j) :
    |frame u i j-frame v i j|≤3*d := by
  have hd := (abs_nonneg _).trans (p i)
  have h : frame u i j-frame v i j=
      (weight v-weight u)*(u i*u j)+weight v*(v i*v j-u i*u j) := by
    simp only [frame,update,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
    ring
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (weight v),abs_sub_comm (weight v),abs_sub_comm (v i*v j),
    abs_of_nonneg (weight_bounds v).1]
  refine (add_le_add (mul_le_mul (p.weight_diff x y) (x.product i j)
    (abs_nonneg _) (by positivity)) (mul_le_mul (weight_bounds v).2
    (p.pair x y i j) (abs_nonneg _) (by norm_num))).trans ?_
  linarith

theorem Change.frame_diff (p : Change u v d) (x : Small u) (y : Small v) :
    ‖frame u-frame v‖≤9*d := by
  have hd := (abs_nonneg _).trans (p 0)
  rw [show 9*d=3*(3*d) by ring]
  exact norm_le_three_of_entries (by positivity) (p.frame_entry x y)

end Ricci5.PeriodMoments.KummerGraph
