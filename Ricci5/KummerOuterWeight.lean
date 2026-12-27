import Ricci5.KummerOuterTube

/-! # Uniform integrable weights for translated axes -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

theorem weight_pos (v : N) (y : Y) : 0 < weight v y := by
  have h := size_pos y
  exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by unfold side; positivity)
    (mul_nonneg (by unfold side; positivity) (pole_pos _)))

theorem basic (v : N) (y : Y) : (size y ^ 8)⁻¹ ≤ weight v y :=
  le_add_of_nonneg_right (mul_nonneg (by unfold side; positivity)
    (mul_nonneg (by unfold side; positivity) (pole_pos _)))

theorem cube (v : N) (y : Y) :
    (size y ^ 8)⁻¹ * (radius v y^3)⁻¹ ≤ weight v y := by
  have w := size_pos y
  by_cases h : radius v y < 1
  · have eq : pole (off y.2-v) = (radius v y^3)⁻¹ :=
      indicator_of_mem (mem_ball_zero_iff.mpr h) _
    refine le_trans (b:=tube v y) ?_ (le_add_of_nonneg_left (by positivity))
    rw [tube,eq,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by have := radius_nonneg v y; positivity)
    have a : 1 + ‖y.1‖ ≤ size y := add_le_add le_rfl (norm_fst_le y)
    have d : 1 + ‖y.2 0‖ ≤ size y :=
      add_le_add le_rfl ((PiLp.norm_apply_le y.2 _).trans (norm_snd_le y))
    rw [side,side,← mul_inv]
    apply inv_anti₀ (by positivity)
    calc
      _ ≤ size y ^ 2 * size y ^ 2 := by gcongr
      _ = size y ^ 4 := by ring
      _ ≤ size y ^ 8 := pow_le_pow_right₀ (size_one y) (by decide)
  · apply le_trans _ (basic v y)
    exact mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (le_of_not_gt h)))

theorem absorb (h : n ≤ 3) (v : N) (y : Y) :
    (size y ^ 8)⁻¹ * (radius v y ^ n)⁻¹ ≤ weight v y := by
  by_cases z : n = 0
  · simpa [z] using basic v y
  have w := size_pos y
  have m := radius_nonneg v y
  rcases m.eq_or_lt with k|k
  · simpa [←k,z] using (weight_pos v y).le
  rcases le_total (radius v y) 1 with p|p
  · exact le_trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_of_le_one m p h)) (by positivity)) (cube v y)
  exact le_trans (mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ p))) (basic v y)

def total := ∫ y, weight 0 y

theorem total_nonneg : 0 ≤ total := integral_nonneg fun _ => (weight_pos _ _).le

end Ricci5.Outer
