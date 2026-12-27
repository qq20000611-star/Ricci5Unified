import Ricci5.KummerShelterPlane
import Ricci5.KummerMarkOuter
import Ricci5.KummerMarkAnnular

/-! # Quaternion rotation differentiates to the pure gauge connection -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

open Kummer.Forms
open scoped Quaternion

def rotateAt (p : Spin × C2) := rotate (PeriodFrame.lift p.1) p.2

theorem rotate_smooth (h : Band v) (q : C2) :
    ContDiffAt ℝ ∞ rotateAt (v,q) :=
  Mark.rotate_smooth ((lift_smoothAt h.1).comp (v,q) contDiffAt_fst) contDiffAt_snd

theorem rate (h : Band v) (w : Spin) (q : C2) :
    PeriodFrame.lift v * quat (ALE.orbit (spin v w) q) =
      fderiv ℝ PeriodFrame.lift v w * quat q := by
  let Q := PeriodFrame.lift ∘ ray v w
  have l := line ((lift_smoothAt h.1).differentiableAt (by simp)) w
  have d : DifferentiableAt ℝ Q 0 := l.differentiableAt
  have u : ∀ᶠ s in 𝓝 (0:ℝ), Quaternion.normSq (Q s) = 1 :=
    ((ray_tendsto v w).eventually h.nearby).mono fun _ k => k.unit
  have b := ALE.orbit_rate d u q
  change PeriodFrame.lift (ray v w 0) * quat (ALE.orbit (ALE.angular (PeriodFrame.lift ∘
    ray v w) 0) q) = deriv Q 0 * quat q at b
  rw [ray_zero,h.angle,show deriv Q 0 = _ from l.deriv] at b
  exact b

theorem rotate_d (h : Band v) (w : Spin) (q y : C2) :
    fderiv ℝ rotateAt (v,q) (w,y) =
      rotate (PeriodFrame.lift v) (ALE.orbit (spin v w) q + y) := by
  have l := line ((lift_smoothAt h.1).differentiableAt (by simp)) w
  have t := line ((rotate_smooth h q).differentiableAt (by simp)) (w,y)
  have a := quat.hasFDerivAt.comp_hasDerivAt 0 (ray_diff q y)
  have b := l.mul a
  have e : (fun r => quat (rotateAt (ray (v,q) (w,y) r))) =
      fun r => PeriodFrame.lift (ray v w r) * quat (ray q y r) := by
    funext r
    rw [rotateAt,rotate_quat]
    rfl
  apply quat.injective
  have u := quat.hasFDerivAt.comp_hasDerivAt 0 t
  rw [rotate_quat,map_add,mul_add,rate h]
  simpa only [ray_zero,Function.comp_apply] using! u.unique (b.congr_of_eventuallyEq e.eventuallyEq)

end Ricci5.Shelter
