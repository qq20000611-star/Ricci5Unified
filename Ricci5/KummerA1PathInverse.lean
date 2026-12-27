import Ricci5.KummerA1LinearSystem

/-! # Small operator inversion and uniqueness of the vector integral equation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

def volterraOp (M : CoeffPath) : VecPath →L[ℝ] VecPath := 1 - system M
def solution (M : CoeffPath) (v : VecPath) : VecPath := (volterraOp M).inverse v
def SmallPath (M : CoeffPath) := 4 * ‖M‖ ≤ 1/2

variable {M : CoeffPath} {v A : VecPath}

theorem SmallPath.invertible (b : SmallPath M) : (volterraOp M).IsInvertible := by
  have r : ‖system M‖ < 1 := (system_norm M).trans_lt (by unfold SmallPath at b; linarith)
  obtain ⟨w,e⟩ : IsUnit (volterraOp M) := by
    unfold volterraOp
    exact @IsUnit.one_sub_of_norm_lt_one (VecPath →L[ℝ] VecPath) _ _ (system M) r
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=(↑w⁻¹ : VecPath →L[ℝ] VecPath))
  · rw [←e]
    exact w.val_inv
  rw [←e]
  exact w.inv_val

theorem SmallPath.eq_solution (b : SmallPath M) :
    solution M v = A ↔ A = v + system M A := by
  rw [solution,b.invertible.inverse_apply_eq]
  change v = A - system M A ↔ _
  rw [eq_sub_iff_add_eq,eq_comm]

theorem SmallPath.integral (b : SmallPath M) (v : VecPath) :
    solution M v = v + system M (solution M v) := b.eq_solution.mp rfl

theorem SmallPath.bound (b : SmallPath M) (v : VecPath) :
    ‖solution M v‖ ≤ 2 * ‖v‖ := by
  have h : ‖solution M v‖ ≤ ‖v‖ + ‖drive M (solution M v)‖ :=
    (congrArg norm (b.integral v)).trans_le (norm_add_le _ _)
  have g := mul_le_mul_of_nonneg_right (show 4 * ‖M‖ ≤ 1/2 from b)
    (norm_nonneg (solution M v))
  linarith [drive_bound M (solution M v)]

end Ricci5.Kummer.AxisChart
