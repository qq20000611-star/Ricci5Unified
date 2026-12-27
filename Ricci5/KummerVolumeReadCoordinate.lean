import Ricci5.KummerCapTestFeedback
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Measurable change to the phase-independent squared cone radius -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.VolumeRead

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open CapTest Kato Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin fromEuler eulerJac inBasis)
open Spatial (form unit)
variable {Q T : Space4 → Mat4} {b : ℝ}

def displacement (a r : ℝ) := if a < r then discRoot a r else r-a
def distance (a w : ℝ) := if 0 < w then ALE.rad (a^2) w else w+a

def radialEquiv (ha : 0 < a) : ℝ ≃ᵐ ℝ where
  toFun := displacement a
  invFun := distance a
  left_inv r := by
    unfold displacement distance
    split_ifs with k p q
    · exact ALE.to_from_rad ha k
    · exact (p (disc_pos ha k)).elim
    · linarith
    · ring
  right_inv w := by
    unfold displacement distance
    split_ifs with k p q
    · exact ALE.from_to_rad a k.le
    · exact (p (ALE.rad_gt ha k)).elim
    · linarith
    · ring
  measurable_toFun := by
    unfold displacement discRoot
    exact Measurable.ite measurableSet_Ioi (by fun_prop) (by fun_prop)
  measurable_invFun := by
    unfold distance ALE.rad
    exact Measurable.ite measurableSet_Ioi (by fun_prop) (by fun_prop)

theorem radial_apply (ha : 0 < a) (e : a < r) :
    radialEquiv ha r = discRoot a r := ite_eq_left e

theorem range (ha : 0 < a) : radialEquiv ha '' Ioi a = Ioi 0 := by
  ext w
  constructor
  · rintro ⟨r,e,rfl⟩
    rw [radial_apply ha e]
    exact disc_pos ha e
  · intro e
    exact ⟨ALE.rad (a^2) w,ALE.rad_gt ha e,(radial_apply ha (ALE.rad_gt ha e)).trans
      (ALE.from_to_rad a (le_of_lt e))⟩

end Ricci5.VolumeRead
