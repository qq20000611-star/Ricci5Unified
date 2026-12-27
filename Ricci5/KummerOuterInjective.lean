import Ricci5.KummerOuterTips

/-! # Quantitative comparison of the metric and lattice conventions -/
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

open Kummer
open Kummer.AxisHeat.ProductLattice (tail)
variable [FlatShape]

theorem lattice_coord (x : E) (i : Ix) :
    ‖normedMap angles x i‖ ≤ 2*shapeBound*‖x‖ := by
  rw [normed_apply,PiLp.smul_apply,smul_eq_mul]
  cases i using Fin.cases with
  | zero =>
    rw [angles_apply,ProductLattice.join_zero,norm_mul,Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul _ (PiLp.norm_apply_le x 0) (norm_nonneg _) (by have := shape_pos; positivity)
    exact (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi] : 1 ≤ 2*Real.pi)).trans
      (by linarith [shape_one])
  | succ j =>
    have a : ‖tail x‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun k => PiLp.norm_apply_le x k.succ
    rw [← ProductLattice.tail_apply,angles_apply,ProductLattice.tail_join,radians_value,
      Pi.smul_apply,smul_eq_mul,←mul_assoc,show (2*Real.pi)⁻¹*(4*Real.pi) = 2 by
        field_simp;ring,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans
      ((basis_bound _).trans (mul_le_mul_of_nonneg_left a shape_pos.le))) (by norm_num)

theorem lattice_op : ‖(normedMap angles).toContinuousLinearMap‖ ≤ 5*shapeBound := by
  have h := shape_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖normedMap angles x‖ ≤ _
  rw [PiLp.norm_eq_of_L2,Real.sqrt_le_left (by positivity)]
  calc
    _ ≤ ∑ _ : Ix, (2*shapeBound*‖x‖)^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (lattice_coord x i) 2
    _ ≤ _ := by norm_num [Ix]; nlinarith [sq_nonneg (shapeBound*‖x‖)]

theorem core_injective : coreRadius ≤ physical.ι := by
  change coreRadius ≤ (op (normedMap angles))⁻¹/2
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← one_div,le_div_iff₀ (op_pos _)]
  have h : op (normedMap angles) ≤ 6*shapeBound := by
    unfold op; linarith [lattice_op,shape_one]
  have j := mul_le_mul_of_nonneg_left h coreRadius_pos.le
  have u := shape_core
  norm_num [gateRadius] at u
  linarith

end Ricci5.Outer
