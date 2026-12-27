import Ricci5.KummerBoltMomentContinuity

/-! # Support and absolute size of the exact signed cutoff -/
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

open Kummer.Radial

theorem mask_bound (a r : ℝ) : |mask a r| ≤ 2 := by
  let x := 2*r/VolumeRead.opening (a^2)
  change |ExactCut.shape x| ≤ _
  rw [ExactCut.shape,ExactCut.blend,abs_le]
  constructor <;> linarith [cutoff_nonneg x,cutoff_le_one x,cutoff_nonneg (x/2),cutoff_le_one (x/2),
    cutoff_nonneg (x/4),cutoff_le_one (x/4)]

theorem mask_range (h : 0 < a) (b : mask a (distanceR a w) ≠ 0) :
    a * distanceR 1 w ≤ 4 * Real.sqrt a := by
  have l : VolumeRead.opening (a^2) = Real.sqrt a := by
    rw [VolumeRead.opening,Real.sqrt_sq h.le]
  rw [mask,l,distance_scale] at b
  exact le_of_not_gt fun r => b (ExactCut.outer (Real.sqrt_pos.mpr h) r)

variable [FlatShape]

theorem span_le (w : OpenChart) : BoltRate.span (pos w) ≤ distanceR 1 w := by
  have l := distanceR_gt one_pos w
  apply max_le l.le
  have h := BoltProfile.quartic w
  refine Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
  nlinarith [sq_nonneg (distanceR 1 w),radiusSq_nonneg (pos w)]

theorem keep_bound (S : ℝ) (p : C2) : |CapRead.keep S p| ≤ 1 := by
  rw [CapRead.keep_eq,abs_of_nonneg (cutoff_nonneg _)]
  exact cutoff_le_one _

end Ricci5.BoltMoment
