import Ricci5.KummerA7Lag

/-! # The interpolation cost, including both null cases -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A7

variable {A B C t : ℝ}

theorem optimizer (a : 0 < A) (b : 0 < B) :
    ∃ h : ℝ, 0 < h ∧ h * A = price A B ∧ B * h ^ (-(3/2) : ℝ) = price A B := by
  let h := (B / A) ^ (2/5 : ℝ)
  have d := div_pos b a
  have i : 0 < h := Real.rpow_pos_of_pos d _
  have v : h*A = price A B := by
    unfold h price
    rw [Real.div_rpow b.le a.le,div_mul_eq_mul_div,div_eq_iff (by positivity),mul_assoc,
      mul_left_comm, ←Real.rpow_add a,show (3/5:ℝ)+2/5 = 1 by norm_num,Real.rpow_one]
  refine ⟨h,i,v,?_⟩
  have e : h ^ (5/2 : ℝ)*A = B := by
    unfold h
    rw [←Real.rpow_mul d.le,show (2/5:ℝ)*(5/2) = 1 by norm_num,Real.rpow_one,div_mul_cancel₀ _ a.ne']
  calc
    _ = (h ^ (5/2:ℝ)*A)*h ^ (-(3/2) : ℝ) := by rw [e]
    _ = price A B := by
      rw [mul_right_comm,←Real.rpow_add i,show (5/2:ℝ) + -(3/2) = 1 by norm_num,Real.rpow_one,v]

theorem integral_lag (a : 0 ≤ A) (b : 0 ≤ B) :
    (∫ u in Ioi 0, lag A B u) ≤ 5/3*price A B := by
  rcases a.eq_or_lt with rfl|ap
  · have e : lag 0 B = fun _ => 0 := funext fun x =>
      le_antisymm (min_le_left _ _) (lag_nonneg le_rfl b _)
    rw [e,integral_zero]
    exact mul_nonneg (by norm_num) (price_nonneg le_rfl b)
  rcases b.eq_or_lt with rfl|bp
  · simp [lag,price,min_eq_right a,Real.zero_rpow]
  obtain ⟨h,d,l,j⟩ := optimizer ap bp
  refine (lag_split a b d).2.trans_eq ?_
  rw [l,mul_assoc,j]
  ring

theorem charge_bound (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C) (p : 0 ≤ t) :
    (∫ s in Ioo 0 t, lag A (C*B) (t-s)) ≤
      (5/3*C ^ (2/5 : ℝ)) * price A B := by
  have i := mul_nonneg c b
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le p,
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,intervalIntegral.integral_of_le p]
  refine (setIntegral_mono_set (lag_split a i zero_lt_one).1
    (Eventually.of_forall (lag_nonneg a i))
    (Eventually.of_forall (show Ioc 0 t ⊆ Ioi (0:ℝ) from fun _ u => u.1))).trans ?_
  refine (integral_lag a i).trans_eq ?_
  unfold price
  rw [Real.mul_rpow c b]
  ring

end Ricci5.A7
