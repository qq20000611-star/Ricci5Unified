import Ricci5.KummerALEProject

/-! # Inverse marked axes for the three compact multipliers -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer.PeriodFrame
open scoped Quaternion
variable {q p : ℍ} {Q : ℝ → ℍ} {A : ℝ → Spin} {U : ℝ → Spin} {B f : ℝ → ℝ}

def pure (v : Spin) := imaginary (v 0) (v 1) (v 2)
def localAxes (q : ℍ) (v : Spin) := axes (star q * pure v * q)

theorem flat_pure (v : Spin) : flat (pure v) = v := by
  funext i
  fin_cases i <;> rfl

theorem pure_flat (h : q.re = 0) : pure (flat q) = q := by
  ext <;> simp [pure,imaginary,flat_eq,h]

theorem re_zero (q p : ℍ) (h : p.re = 0) : (q * p * star q).re = 0 := by
  simp [h]
  ring

theorem local_world (h : Quaternion.normSq q = 1) (v : Spin) :
    localAxes q (world q v) = v := by
  rw [localAxes,world,pure_flat (re_zero _ _ (show (body v).re = 0 from rfl)),←mul_assoc,
    ←mul_assoc,unit_left h,one_mul,mul_assoc,unit_left h,mul_one,axes_body]

theorem world_local (h : Quaternion.normSq q = 1) (v : Spin) :
    world q (localAxes q v) = v := by
  have e := re_zero (star q) (pure v) rfl
  rw [star_star] at e
  rw [world,localAxes,body_axes e,←mul_assoc,←mul_assoc,unit_right h,one_mul,
    mul_assoc,unit_right h,mul_one,flat_pure]

theorem world_zero (q : ℍ) : world q 0 = 0 := by simp [world]

theorem world_add (q : ℍ) (u v : Spin) : world q (u+v) = world q u + world q v := by
  simp [world,mul_add,add_mul]

end Ricci5.ALE
