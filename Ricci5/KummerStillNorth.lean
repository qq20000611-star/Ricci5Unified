import Ricci5.KummerStillClosed
import Ricci5.KummerStillRadial
import Ricci5.KummerBoltScalarDense

/-! # Affine cancellation across the entire zero section -/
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

theorem north (h : Mark.Band ξ) (p : C2) : Quiet (patch false) Canvas.frame ξ p := by
  refine BoltScalar.principle (quiet_closed (patch false) _ ξ (fun x => patch_sound h x _)) ?_ p
  intro y m
  rw [← BoltFrame.point_north]
  exact chart_quiet h (ALE.from_mem one_pos m)

end Ricci5.Still
