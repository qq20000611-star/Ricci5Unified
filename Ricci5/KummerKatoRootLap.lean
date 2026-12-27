import Ricci5.KummerKatoRoot

/-! # Computing the divergence of the regularized field -/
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

theorem value_diff (h : FD H x) (p : 0 < ε) : DifferentiableAt ℝ (value H ε) x :=
  (root_deriv (weight_pos p H x)).differentiableAt.comp x (weight_diff h _)

theorem value_grad (h : FD H x) (p : 0 < ε) :
    grad (value H ε) x = velocity H ε x := by
  funext i
  rw [grad,value,dir_comp (root_deriv (weight_pos p H x)) (weight_diff h _),weight_rule h,
    velocity,times,Pi.smul_apply,smul_eq_mul,Function.comp_apply,slope]
  ring

theorem velocity_diff (m : x ∈ chart 1) (h : C2 H x) (p : 0 < ε) : VD (velocity H ε) x :=
  times_diff ((slope_deriv (weight_pos p H x)).differentiableAt.comp x
    (weight_diff (FD_of_C2 h) _)) (variation_diff one_pos m h)

theorem velocity_div (m : x ∈ chart 1) (h : C2 H x) (p : 0 < ε) :
    divergence 1 (velocity H ε) x =
      divergence 1 (variation 1 H) x / (2*value H ε x ^ 3) -
        3/(4*value H ε x ^ 7) * ∑ i, variation 1 H x i ^ 2 := by
  have d := slope_deriv (weight_pos p H x)
  have w := weight_diff (FD_of_C2 h) ε
  rw [velocity,times_div (d.differentiableAt.comp x w) (variation_diff one_pos m h)]
  have u : grad (slope ∘ weight H ε) x ⬝ᵥ variation 1 H x =
      -(3/(4*value H ε x ^ 7) * ∑ i, variation 1 H x i ^ 2) := by
    rw [dotProduct,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [grad,dir_comp d w,weight_rule (FD_of_C2 h)]
    simp only [value,Function.comp_apply]
    ring
  rw [u]
  simp only [slope,Function.comp_apply,value]
  ring

end Ricci5.Kato
