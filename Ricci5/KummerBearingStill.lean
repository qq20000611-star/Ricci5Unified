import Ricci5.KummerBearingGain

/-! # At zero phase the Cartesian linearization is the stationary heat operator -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Bearing

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}
open Kummer.Forms
open scoped Quaternion
variable {a : ℝ} {B : ℍ}

variable [FlatShape]

theorem frozen (u : Stroke) (q : C2) :
    Shelter.plain.input u q = Shelter.plain.input (Still.stop u.value) q := by
  unfold Sheet.input Sheet.twist Sheet.lock Sheet.back Sheet.shear Sheet.dt Sheet.advect
    Sheet.slope Sheet.horizontal Sheet.mixed Sheet.generator Sheet.ambient Sheet.product
    along ticks Shelter.plain
  simp

theorem linear_zero (a : ℝ) (u : Stroke) (q : C2) (H : Jet Canvas.Room) (y z : Canvas.Room) :
    ((sheet a 0).input u q).linear Canvas.frame H y z = 0 := by
  rw [at_zero,frozen,Still.linear]

end Ricci5.Bearing
