import Ricci5.KummerBoltProfileVanish
import Ricci5.EguchiHansonMaterialScale
import Ricci5.KummerTestZoneProbe

/-! # Rescaling the regular Euler shell to unit radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltMoment

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet
open EguchiHanson.Link PeriodForm PeriodMoments.QuaternionFrame
open BoltColumns (point atBox)
open BoltProfile (raw pos e)
open Kummer.Residual
open MeasureTheory
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
variable {a r u t g S T : ℝ} {w : OpenChart} {y : EulerShell} {x v : Space4}
    {i j : Fin 4} {m : Fin 3} {p : C2} {b : Tip} {d : Bool} {ξ : ALE.Spin}
    {H : Bool → C2 → Form C2} {Q : Space4 → Mat4}

def loc (a : ℝ) (w : OpenChart) := coords (Link.dilate a (atBox w))

theorem loc_zero (a : ℝ) (w : OpenChart) : loc a w 0 = a * distanceR 1 w := rfl
theorem loc_chart (h : 0 < a) (w : OpenChart) : loc a w ∈ chart a := by
  refine ⟨?_,(BoltColumns.mem w).2⟩
  rw [loc_zero]
  simpa using mul_lt_mul_of_pos_left (distanceR_gt one_pos w) h

theorem loc_open (h : 0 < a) (l : y ∈ regularBox a) :
    loc a (toOpen h y) = coords y := by
  have j : Link.dilate a (atBox (toOpen h y)) = y := by
    apply Prod.ext
    · change a * distanceR 1 (toOpen h y) = y.1
      rw [←distance_scale,distanceR_pull h l]
    · change (toOpen h y).val.2 = y.2
      rw [toOpen_eq h l]
      rfl
  rw [loc,j]

theorem root (a r : ℝ) : discRoot a (a*r) = a^2 * discRoot 1 r := by
  rw [discRoot,discRoot,show (a*r)^4-a^4=(a^2)^2*(r^4-1^4) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]

def stretch (a : ℝ) (x : Space4) : Space4 := ![a^2*x 0,x 1,x 2,x 3]

theorem from_loc (a : ℝ) (w : OpenChart) : ALE.fromEuler a (loc a w) = stretch a (raw w) := by
  funext i
  fin_cases i
  · exact root a (distanceR 1 w)
  all_goals rfl

theorem scaled (a : ℝ) (x : Space4) (d : Bool) :
    BoltFrame.point d (stretch a x) = CapScale.dilate a (BoltFrame.point d x) := by
  apply Prod.ext
  · rfl
  change ((↑(a^2*x 0 * BoltFrame.den d x ^ 2) : ℂ) * phase (x 3 + BoltFrame.angle d x)) =
    (a^2:ℝ) • ((↑(x 0 * BoltFrame.den d x ^ 2) : ℂ) * phase (x 3 + BoltFrame.angle d x))
  rw [Complex.real_smul]
  push_cast
  ring

end Ricci5.BoltMoment
