import Ricci5.KummerAreaBalanceMap
import Ricci5.KummerMarkedVolume

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Explicit inversion of the common volume factor. The quadratic
period defect makes the compensating radial change algebraic. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open Concentration

theorem balanceRoot_pos (P : BackgroundScale) {u : Tip → ℝ}
    (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) : 0 < balanceRoot P u :=
  lt_of_lt_of_le (by norm_num) (balance_bounds P hu).1

theorem balanced_volume {P : BackgroundScale} (sm : SmallScale P capScaleThreshold)
    {u : Tip → ℝ} (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    (balanceRoot P u)^2 * markedVolume P (balanceMap P u) = actualVolume P := by
  have pos := balanceRoot_pos P hu
  have pi := Real.pi_pos
  have key (b : Tip) : balanceRoot P u * (1 + balanceMap P u b / Real.pi) =
      1 + u b / Real.pi := by
    unfold balanceMap
    field_simp
    ring
  rw [marked_volume_eq sm (balanceMap_mem P hu),mul_sub,Finset.mul_sum]
  have h (b : Tip) :
      balanceRoot P u ^ 2 * ((1 + balanceMap P u b / Real.pi) ^ 2 * tipMass P b) =
        (1 + u b / Real.pi) ^ 2 * tipMass P b := by
    rw [← mul_assoc,← mul_pow,key]
  simp_rw [h]
  rw [balance_square P hu,balance_total,add_sub_cancel_right]

def initialFactor (m : ℝ) (P : BackgroundScale) := Real.sqrt (m / actualVolume P)

theorem initialFactor_pos {m : ℝ} (hm : 0 < m) (P : BackgroundScale) :
    0 < initialFactor m P := Real.sqrt_pos.mpr (div_pos hm (actualVolume_positive P))

theorem balanced_factor (m : ℝ) {P : BackgroundScale} (sm : SmallScale P capScaleThreshold)
    {u : Tip → ℝ} (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) :
    Real.sqrt (m / markedVolume P (balanceMap P u)) =
      balanceRoot P u * initialFactor m P := by
  have pos := balanceRoot_pos P hu
  have vol := markedVolume_pos P (balanceMap P u)
  have e : m / markedVolume P (balanceMap P u) =
      (balanceRoot P u)^2 * (m / actualVolume P) := by
    rw [← balanced_volume sm hu]
    field_simp
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq pos.le,initialFactor]

end Ricci5.Kummer.RealGeometry
