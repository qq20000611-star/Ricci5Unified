import Ricci5.KummerALECancellation
import Ricci5.KummerPeriodFraming

/-! # The body axes of the Euler link in the quaternion marking -/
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

def body : Spin →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := fun v => imaginary (v 2) (v 0) (-v 1)
    map_add' := by intro v w; ext <;> simp [imaginary,add_comm]
    map_smul' := by intro d v; ext <;> simp [imaginary] }

def flat : ℍ →L[ℝ] Spin := LinearMap.toContinuousLinearMap
  { toFun := fun q => ![q.imI,q.imJ,q.imK]
    map_add' := by intro q p; funext i; fin_cases i <;> rfl
    map_smul' := by intro d q; funext i; fin_cases i <;> rfl }

def axes : ℍ →L[ℝ] Spin := LinearMap.toContinuousLinearMap
  { toFun := fun q => ![q.imJ,-q.imK,q.imI]
    map_add' := by intro q p; funext i; fin_cases i <;> simp [add_comm]
    map_smul' := by intro d q; funext i; fin_cases i <;> simp }

def conjugate : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := by intro d q; simp }

theorem body_eq (v : Spin) : body v = imaginary (v 2) (v 0) (-v 1) := rfl
theorem flat_eq (q : ℍ) : flat q = ![q.imI,q.imJ,q.imK] := rfl
theorem axes_eq (q : ℍ) : axes q = ![q.imJ,-q.imK,q.imI] := rfl
theorem conjugate_eq (q : ℍ) : conjugate q = star q := rfl

theorem axes_body (v : Spin) : axes (body v) = v := by
  funext i
  fin_cases i <;> simp [body_eq,axes_eq,imaginary]

theorem body_axes (h : q.re = 0) : body (axes q) = q := by
  ext <;> simp [body_eq,axes_eq,imaginary,h]

theorem bracket (q : ℍ) (v : Spin) :
    q * body v - body v * q = -body (crossProduct3 ((2:ℝ) • axes q) v) := by
  ext <;> simp [body_eq,axes_eq,imaginary,crossProduct3] <;> ring

def world (q : ℍ) (v : Spin) := flat (q * body v * star q)
def angular (Q : ℝ → ℍ) (t : ℝ) := (2:ℝ) • axes (star (Q t) * deriv Q t)

end Ricci5.ALE
