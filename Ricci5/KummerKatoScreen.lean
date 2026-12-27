import Ricci5.KummerKatoAncient

/-! # A strict global barrier of order minus two on the unit Ricci-flat resolution -/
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

def screen (C r : ℝ) := 8 * (C+1) * (4/r^2 - 1/r^3)
def screenD (C r : ℝ) := 8 * (C+1) * (3/r^4 - 8/r^3)
def screenDD (C r : ℝ) := 8 * (C+1) * (24/r^4 - 12/r^5)

theorem derive_power (a : ℝ) (n : ℕ) (h : 0 < r) :
    HasDerivAt (fun t => a/t^n) (-(n:ℝ)*a/r^(n+1)) r := by
  refine ((hasDerivAt_const _ a).div ((hasDerivAt_id' r).pow n) (pow_ne_zero _ h.ne')).congr_deriv ?_
  simp only [Pi.pow_apply]
  cases n
  · simp
  simp only [Nat.add_sub_cancel,pow_succ]
  field_simp
  ring

theorem screen_deriv (C : ℝ) (h : 0 < r) : HasDerivAt (screen C) (screenD C r) r := by
  refine (((derive_power 4 2 h).sub (derive_power 1 3 h)).const_mul (8*(C+1))).congr_deriv ?_
  unfold screenD
  norm_num
  left
  ring

theorem screen_deriv₂ (C : ℝ) (h : 0 < r) : HasDerivAt (screenD C) (screenDD C r) r := by
  refine (((derive_power 3 4 h).sub (derive_power 8 3 h)).const_mul (8*(C+1))).congr_deriv ?_
  unfold screenDD
  norm_num
  left
  ring

theorem screen_size (p : 0 ≤ C) (h : 1 < r) :
    0 ≤ screen C r ∧ screen C r ≤ 32*(C+1)/r^2 := by
  have a := zero_lt_one.trans h
  unfold screen
  constructor
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (by field_simp; linarith))
  · field_simp
    linarith

theorem screen_strict (p : 0 ≤ C) (h : 1 < r) :
    lap r (screenD C r) (screenDD C r) < -(16/r^6)*C := by
  have a := zero_lt_one.trans h
  have eq : lap r (screenD C r) (screenDD C r) =
      8*(C+1)*(-3/r^5 + (15-32*r)/r^9) := by
    unfold lap screenD screenDD
    field_simp
    ring
  rw [eq]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
    (by positivity)) ?_
  field_simp
  nlinarith

end Ricci5.Kato
