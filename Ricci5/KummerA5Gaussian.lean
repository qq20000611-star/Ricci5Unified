import Ricci5.KummerA5Join
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # The axial marginal of the lifted Gaussian and its exact normalization -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def bell (x : ℝ) := Real.exp (-(1/4:ℝ) * x^2)
def Z := Real.sqrt (4 * Real.pi)
def normalBell (w : Normal) := Real.exp (-(1/4:ℝ) * ∑ i, w i ^ 2)
def fibreMass := ∫ w, normalBell w

theorem Z_pos : 0 < Z := by unfold Z; positivity
theorem bell_integral : (∫ x, bell x) = Z := by
  unfold bell; rw [integral_gaussian,Z]; congr 1; ring

theorem fibre_nn : 0 ≤ fibreMass := integral_nonneg (fun _ => (Real.exp_pos _).le)

def coords : E ≃ᵐ ℝ × Normal :=
  (MeasurableEquiv.toLp 2 (Ix → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) 0)

theorem coordinates : MeasurePreserving coords :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp Ix).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) 0)

theorem marginal (G : ℝ → ℝ) :
    (∫ y : E, Real.exp (-(1/4:ℝ)*‖y‖^2) * G (coord y 0)) =
      (∫ x, bell x * G x) * fibreMass := by
  let f := fun a : ℝ × Normal => bell a.1 * G a.1 * normalBell a.2
  have a (y : E) : Real.exp (-(1/4:ℝ)*‖y‖^2) * G (coord y 0) = f (coords y) := by
    have h : ‖y‖^2 = (coords y).1^2 + ∑ i, (coords y).2 i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
      simp only [Real.norm_eq_abs,sq_abs]
      rfl
    rw [h,mul_add,Real.exp_add]
    exact mul_right_comm _ (normalBell (coords y).2) (G (coords y).1)
  simp_rw [a]
  rw [coordinates.integral_comp' f,Measure.volume_eq_prod ℝ Normal]
  exact integral_prod_mul (fun x => bell x * G x) normalBell

theorem mass_scale {t : ℝ} (v : 0 < t) :
    power t = ((Real.sqrt t)^5)⁻¹ := by
  rw [power,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast v.le,←Real.rpow_neg v.le]
  congr 1; norm_num

theorem marginal_time {t : ℝ} (v : 0 < t) (G : ℝ → ℝ) :
    power t * (∫ y : E, gaussian (t,y) * G (coord y 0)) =
      (∫ x, bell x * G (Real.sqrt t * x)) * fibreMass := by
  have l := Measure.integral_comp_smul_of_nonneg volume
    (fun y : E => gaussian (t,y) * G (coord y 0)) (Real.sqrt t) (hR:=Real.sqrt_nonneg _)
  rw [mass_scale v,←marginal (fun x => G (Real.sqrt t*x))]
  simp only [E,Ix,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul] at l
  rw [←l]
  apply integral_congr_ae
  filter_upwards with y
  simp only [coord,PiLp.smul_apply,smul_eq_mul,gaussian,argument,norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg t),mul_pow,Real.sq_sqrt v.le]
  congr 2
  field_simp

end Ricci5.Kummer.Terminal
