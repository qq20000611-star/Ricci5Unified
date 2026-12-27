import Ricci5.KummerTipMass

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A common scale factor balancing the independent area increments.
Its square is a weighted average of one and the squared area ratios,
with weights given by the actual volume and the individual tip losses. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry

def balanceRadicand (P : BackgroundScale) (u : Tip → ℝ) : ℝ :=
  1 + (∑ b, ((1 + u b/Real.pi)^2 - 1) * tipMass P b) / referenceMass P

def balanceRoot (P : BackgroundScale) (u : Tip → ℝ) : ℝ :=
  Real.sqrt (balanceRadicand P u)

theorem balance_total (P : BackgroundScale) (u : Tip → ℝ) :
    balanceRadicand P u * referenceMass P =
      actualVolume P + ∑ b, (1 + u b/Real.pi)^2 * tipMass P b := by
  rw [balanceRadicand,add_mul,one_mul,div_mul_cancel₀ _ (referenceMass_positive P).ne']
  simp only [sub_mul,one_mul,Finset.sum_sub_distrib,tipMass_sum]
  ring

theorem balance_ratio_bounds {u : Tip → ℝ} (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8))
    (b : Tip) : 7/8 ≤ 1 + u b/Real.pi ∧ 1 + u b/Real.pi ≤ 9/8 := by
  rw [mem_closedBall,dist_zero_right] at hu
  have h := (norm_le_pi_norm u b).trans hu
  rw [Real.norm_eq_abs,abs_le] at h
  have low : -(1/8) ≤ u b/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [h.1])
  have high : u b/Real.pi ≤ 1/8 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [h.2])
  constructor <;> linarith

theorem balance_radicand_bounds (P : BackgroundScale) {u : Tip → ℝ}
    (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    (7/8:ℝ)^2 ≤ balanceRadicand P u ∧ balanceRadicand P u ≤ (9/8:ℝ)^2 := by
  have low : (7/8:ℝ)^2 * ∑ b, tipMass P b ≤ ∑ b, (1 + u b/Real.pi)^2 * tipMass P b := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (balance_ratio_bounds hu b).1 2) (tipMass_positive P b).le
  have high : (∑ b, (1 + u b/Real.pi)^2 * tipMass P b) ≤ (9/8:ℝ)^2 * ∑ b, tipMass P b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (tipMass_positive P b).le
    have h := balance_ratio_bounds hu b
    exact pow_le_pow_left₀ (by linarith [h.1]) h.2 2
  rw [tipMass_sum] at low high
  constructor <;> apply le_of_mul_le_mul_right _ (referenceMass_positive P) <;>
    rw [balance_total] <;> linarith [actualVolume_positive P]

theorem balance_bounds (P : BackgroundScale) {u : Tip → ℝ}
    (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    7/8 ≤ balanceRoot P u ∧ balanceRoot P u ≤ 9/8 := by
  obtain ⟨lo,hi⟩ := balance_radicand_bounds P hu
  unfold balanceRoot
  constructor
  · simpa only [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 7/8)] using Real.sqrt_le_sqrt lo
  · simpa only [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 9/8)] using Real.sqrt_le_sqrt hi

theorem balance_square (P : BackgroundScale) {u : Tip → ℝ}
    (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    (balanceRoot P u)^2 = balanceRadicand P u :=
  Real.sq_sqrt ((sq_nonneg _).trans (balance_radicand_bounds P hu).1)

theorem balance_zero (P : BackgroundScale) : balanceRoot P 0 = 1 := by
  simp [balanceRoot,balanceRadicand]

end Ricci5.Kummer.RealGeometry
