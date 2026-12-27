import Ricci5.KummerKatoRootLap

/-! # Nonnegative curvature defect after taking the critical power -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

theorem root_inequality {u l d g S : ℝ} (b : 0 < u) (a : 0 ≤ l) (h : S ≤ u^4)
    (k : 3*d ≤ 2*S*l) (r : ℝ) :
    48/r^6 * g/u^3 ≤ ((l - 16/r^6*S + 96/r^6*g)/(2*u^3) - 3/(4*u^7)*d) + 8/r^6*u := by
  have v : 0 ≤ l/(2*u^3) - 3/(4*u^7)*d := by
    have e := k.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) a)
    apply sub_nonneg.mpr
    field_simp
    linarith only [e]
  have j : 0 ≤ (8/r^6) * (u^4-S) / u^3 :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) (by positivity)
  apply sub_nonneg.mp
  refine (add_nonneg v j).trans_eq ?_
  by_cases q : r = 0
  · simp [q]
  field_simp
  ring

theorem Static.lower (b : Static H C) (m : y ∈ regularBox 1) (p : 0 < ε) :
    48/y.1^6 * gap (H (coords y)) / value H ε (coords y)^3 ≤
      divergence 1 (velocity H ε) (coords y) + 8/y.1^6 * value H ε (coords y) := by
  rw [velocity_div (coords_chart m) (b.normal.some.tensor.c2 m) p,b.identity m]
  have h : sizeSq H (coords y) ≤ value H ε (coords y)^4 := by
    rw [value,Function.comp_apply,root_four (weight_pos p _ _).le]
    exact le_add_of_nonneg_right p.le
  exact root_inequality (value_pos p _ _) (speed_nonneg _ _ _) h
    (refined (b.left _ m) (b.div_zero m)) _

end Ricci5.Kato
