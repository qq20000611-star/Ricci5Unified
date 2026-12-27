import Ricci5.KummerStillSwap
import Ricci5.KummerStillNorth

/-! # Uniform cancellation of both affine charts including the exceptional sphere -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Still

open Kummer Kummer.Residual Kummer.PeriodFrame Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open ALE (Spin)
open EguchiHanson EguchiHanson.AngularForms
open Pencil
variable [FlatShape] {u : Stroke} {x : Space4} {ξ : Spin}
    {p : C2} {d : Bool}

open Meridian

theorem affine (h : Mark.Band ξ) (d : Bool) (p : C2) :
    Quiet (patch d) Canvas.frame ξ p := by
  cases d
  · exact north h p
  refine closure_minimal (s:=BoltScalar.free)
    (t:={y | Quiet (patch true) Canvas.frame ξ y}) ?_
    (quiet_closed _ _ _ (fun x => patch_sound h x true)) (BoltScalar.dense p)
  intro q k
  exact (north h (affineChange q)).pull (swap k.1 ξ) (patch_sound h _ _)
    (patch_sound h _ _) (ContinuousLinearEquiv.refl ℝ C2) _

end Ricci5.Still
