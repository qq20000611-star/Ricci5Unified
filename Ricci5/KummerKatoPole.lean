import Ricci5.KummerKatoDirection

/-! # The co-closed inverse-fourth-power generator and its Leibniz rule -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

def pole (x : Space4) : Mat4 := (1 / x 0 ^ 4) • generator 2

theorem pole_diff (m : x ∈ chart 1) : FD pole x := by
  have h := power_deriv (show 0 < x 0 from zero_lt_one.trans m.1) 1
  intro i j
  exact (radial_diff h).mul_const (generator 2 i j)

theorem pole_closed (m : x ∈ chart 1) : delta 1 pole x = 0 := by
  have h : 0 < x 0 := zero_lt_one.trans m.1
  have u := power_deriv h 1
  have d := (disc_pos one_pos m.1).ne'
  funext k
  rw [delta,Fin.sum_univ_succ]
  unfold pole
  rw [radialNabla_zero one_pos m u]
  simp only [radialNabla_succ one_pos m u,Fin.sum_univ_three]
  fin_cases k <;> norm_num [generator,quaternionMatrix,matrixBracket,Matrix.mul_apply,
    Fin.sum_univ_four,Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,
    Matrix.tail_cons,rate,radialRate,radialLength]
  field_simp
  ring

theorem delta_times (h : DifferentiableAt ℝ f x) (p : FD H x) :
    delta 1 (fun y => f y • H y) x = H x *ᵥ grad f x + f x • delta 1 H x := by
  funext j
  simp only [delta,nabla_scale _ h p,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Pi.add_apply,Pi.smul_apply,Finset.sum_add_distrib,Matrix.mulVec,dotProduct,grad,Finset.mul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem pole_rigid (m : x ∈ chart 1) (h : DifferentiableAt ℝ f x)
    (g : delta 1 (fun y => f y • pole y) x = 0) : grad f x = 0 := by
  rw [delta_times h (pole_diff m),pole_closed m,smul_zero,add_zero,pole,Matrix.smul_mulVec] at g
  have d := zero_lt_one.trans m.1
  have u := (smul_eq_zero.mp g).resolve_left (by positivity)
  have e := congrArg (Matrix.mulVec (generator 2)) u
  rw [Matrix.mulVec_mulVec,generator_square,Matrix.neg_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero] at e
  exact neg_eq_zero.mp e

end Ricci5.Kato
