import Ricci5.KummerOuterSplit

/-! # An integrable majorant after two derivatives of a cutoff around the axis -/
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

def pole (x : N) := (ball (0:N) 1).indicator (fun u => (‖u‖^3)⁻¹) x

theorem pole_pos (x : N) : 0 ≤ pole x :=
  indicator_nonneg (fun _ _ => by positivity) x

theorem pole_int : Integrable pole := by
  have q : Module.finrank ℝ N = 4 := by simp [N]
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  apply integrableOn_ball_of_norm_le_rpow (μ:=volume) (C:=1) (α:=3)
    (by rw [q]; norm_num) (by rw [q]; norm_num)
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),one_mul,Real.rpow_neg (norm_nonneg x),
      Real.rpow_ofNat]
  · exact (measurable_norm.pow_const (3:ℕ)).inv.aestronglyMeasurable

def side (x : ℝ) := ((1+‖x‖)^2)⁻¹

theorem side_int : Integrable side := by
  have h := integrable_one_add_norm (E:=ℝ) (μ:=volume)
    (show (Module.finrank ℝ ℝ:ℝ) < 2 by simp)
  exact h.congr (Eventually.of_forall fun x => by
    dsimp only
    rw [Real.rpow_neg (by positivity),Real.rpow_ofNat]; rfl)

def tube (v : N) (y : Y) := side y.1 * (side (y.2 0) * pole (off y.2 - v))

theorem tube_eq (v : N) : tube v = (fun p : ℝ × ℝ × N =>
    side p.1 * (side p.2.1 * pole (p.2.2 - v))) ∘ split := by
  funext y; simp only [tube,Function.comp_apply,split_eq]

theorem tube_int (v : N) : Integrable (tube v) := by
  rw [tube_eq]
  exact split_volume.integrable_comp_of_integrable (side_int.mul_prod (side_int.mul_prod
    ((measurePreserving_sub_right volume v).integrable_comp_of_integrable pole_int)))

theorem tube_same (v : N) : (∫ y, tube v y) = ∫ y, tube 0 y := by
  have e (u : N) : (∫ y, tube u y) =
      (∫ t, side t) * ((∫ t, side t) * ∫ x, pole (x-u)) := by
    rw [tube_eq]
    refine (split_volume.integral_comp' (fun p : ℝ × ℝ × N =>
      side p.1 * (side p.2.1 * pole (p.2.2-u)))).trans ?_
    exact (integral_prod_mul side (fun p : ℝ × N => side p.1 * pole (p.2-u))).trans
      (congrArg ((∫ t, side t) * ·) (integral_prod_mul side (fun x => pole (x-u))))
  rw [e,e,integral_sub_right_eq_self,integral_sub_right_eq_self]

def weight (v : N) (y : Y) := (size y ^ 8)⁻¹ + tube v y

theorem base_int : Integrable (fun y : Y => (size y ^ 8)⁻¹) := by
  have h := integrable_one_add_norm (E:=Y) (μ:=volume)
    (show (Module.finrank ℝ Y:ℝ) < 8 by norm_num [Y,E,Ix])
  exact h.congr (Eventually.of_forall fun x => by
    dsimp only
    rw [Real.rpow_neg (by positivity),Real.rpow_ofNat]; rfl)

theorem weight_int (v : N) : Integrable (weight v) := base_int.add (tube_int v)

theorem weight_same (v : N) : (∫ y, weight v y) = ∫ y, weight 0 y := by
  unfold weight
  rw [integral_add base_int (tube_int v),integral_add base_int (tube_int 0),tube_same]

end Ricci5.Outer
