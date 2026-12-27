import Ricci5.KummerAreaBalanceMap

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform variation of the common volume correction on the entire
closed ball of prescribed periods. The constants depend neither on the
background scale nor on how the defect is distributed among the tips. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry

theorem balanceRoot_variation (P : BackgroundScale) {u v : Tip → ℝ}
    (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8))
    (hv : v ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    |balanceRoot P u - balanceRoot P v| ≤ 3 * ‖u-v‖ / Real.pi := by
  have coeff (b : Tip) :
      |(1 + u b/Real.pi)^2 - (1 + v b/Real.pi)^2| ≤ 3 * ‖u-v‖ / Real.pi := by
    obtain ⟨lu,uu⟩ := balance_ratio_bounds hu b
    obtain ⟨lv,uv⟩ := balance_ratio_bounds hv b
    have up : |(1 + u b/Real.pi) + (1 + v b/Real.pi)| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith
    rw [sq_sub_sq,abs_mul,add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos Real.pi_pos,
      mul_div_assoc]
    have h : |u b - v b| ≤ ‖u-v‖ := norm_le_pi_norm (u-v) b
    exact mul_le_mul up (div_le_div_of_nonneg_right h Real.pi_pos.le)
      (by positivity) (by norm_num)
  have sum : 1 ≤ balanceRoot P u + balanceRoot P v := by
    linarith [(balance_bounds P hu).1,(balance_bounds P hv).1]
  have sq : |balanceRoot P u - balanceRoot P v| ≤
      |(balanceRoot P u)^2 - (balanceRoot P v)^2| := by
    rw [sq_sub_sq,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (sum.trans (le_abs_self _))
  refine sq.trans ?_
  apply le_of_mul_le_mul_right _ (referenceMass_positive P)
  rw [balance_square P hu,balance_square P hv,← abs_of_pos (referenceMass_positive P),
    ← abs_mul,sub_mul,balance_total,balance_total,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib,abs_of_pos (referenceMass_positive P)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have sub : (∑ b, tipMass P b) ≤ referenceMass P := by
    rw [tipMass_sum]
    exact sub_le_self _ (actualVolume_positive P).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sub (by positivity : 0 ≤ 3 * ‖u-v‖ / Real.pi))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [← sub_mul,abs_mul,abs_of_pos (tipMass_positive P b)]
  exact mul_le_mul_of_nonneg_right (coeff b) (tipMass_positive P b).le

theorem balanceRoot_size (P : BackgroundScale) {u : Tip → ℝ}
    (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    |balanceRoot P u - 1| ≤ 3 * ‖u‖ / Real.pi := by
  simpa only [balance_zero,sub_zero] using balanceRoot_variation P hu
    (mem_closedBall_self (by positivity))

theorem balanceMap_variation (P : BackgroundScale) {u v : Tip → ℝ}
    (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8))
    (hv : v ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    ‖balanceMap P u - balanceMap P v‖ ≤ 10 * ‖u-v‖ := by
  have lo := (balance_bounds P hu).1
  have pu : 0 < balanceRoot P u := lt_of_lt_of_le (by norm_num) lo
  have pv : 0 < balanceRoot P v := lt_of_lt_of_le (by norm_num) (balance_bounds P hv).1
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 10 * ‖u-v‖)).mpr
  intro b
  have hv' := balanceMap_mem P hv
  rw [mem_closedBall,dist_zero_right] at hv'
  have h := (norm_le_pi_norm (balanceMap P v) b).trans hv'
  rw [Real.norm_eq_abs,balanceMap,abs_le] at h
  have val : |(Real.pi + v b) / balanceRoot P v| ≤ 2*Real.pi := by
    rw [abs_le]
    constructor <;> linarith [Real.pi_pos,h.1,h.2]
  have prod : |((Real.pi + v b) / balanceRoot P v) * (balanceRoot P u - balanceRoot P v)| ≤
      6 * ‖u-v‖ := by
    rw [abs_mul]
    refine (mul_le_mul val (balanceRoot_variation P hu hv) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring
  have eq : balanceMap P u b - balanceMap P v b =
      ((u b - v b) - (Real.pi + v b) / balanceRoot P v *
        (balanceRoot P u - balanceRoot P v)) / balanceRoot P u := by
    unfold balanceMap
    field_simp
    ring
  rw [Pi.sub_apply,Real.norm_eq_abs,eq,abs_div,abs_of_pos pu,div_le_iff₀ pu]
  have diff : |u b - v b| ≤ ‖u-v‖ := norm_le_pi_norm (u-v) b
  refine (abs_sub _ _).trans ((add_le_add diff prod).trans ?_)
  exact le_trans (by linarith [norm_nonneg (u-v)])
    (mul_le_mul_of_nonneg_left lo (by positivity))

theorem balanceMap_size (P : BackgroundScale) {u : Tip → ℝ}
    (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    ‖balanceMap P u‖ ≤ 10 * ‖u‖ := by
  simpa only [balanceMap_zero,sub_zero] using balanceMap_variation P hu
    (mem_closedBall_self (by positivity))

end Ricci5.Kummer.RealGeometry
