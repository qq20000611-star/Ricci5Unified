import Ricci5.KummerBoltTraceTrace

/-! # Two-sided comparison for the scalar trace -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltTrace

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open CapLimit (Model tensor axes place)
open BoltFrame (encode)
open Spatial (standard)
open ProductAtlas (J Fibre live value)
open AxisHeat (E Field Y)
open BoltRate (span mass)
open CovariantScalar (lap)
variable {V : ALE.Spin} {U : Bool → J → Field} {A : J → Field}
    {p q₀ : C2} {d : Bool} {f : Quantity} {w x y : Tangent} {t u T M r : ℝ}

variable [FlatShape]

theorem multiply (V : ALE.Spin) (c : ℝ) {F : Tangent → ℝ}
    (e : ContDiff ℝ 2 F) (w : Tangent) :
    BoltHeat.diffusion V (fun y => c * F y) w = c * BoltHeat.diffusion V F w := by
  have j := CovariantScalar.add frame (G V) (B V) (contDiff_const (c:=(0:ℝ))) e c w
  have u : (fun _ : Tangent => (0:ℝ)) + c • F = fun y => c * F y := by
    ext; simp
  have l : lap frame (G V) (B V) (fun _ => 0) w = 0 := by
    simp [CovariantScalar.lap,CovariantScalar.hess0]
  rw [l,u,zero_add] at j
  exact j

theorem signed (k : Model V T M U) (a : r < T) (c : ℝ) :
    BoltHeat.Subheat V r (fun t z i p => c * tr V U t z i p) where
  band := k.band
  unit := k.area
  continuous i := continuousOn_const.mul (tr_cont k a i)
  glue t m z i p e := congrArg (fun y => c*y) (tr_glue k (m.trans_lt a) z i p e)
  time t m z i p := ((trace_time k (m.trans_lt a) z i p).const_mul c).differentiableAt
  smooth t m i := contDiff_const.mul (tr_smooth k (m.trans_lt a) i)
  pde t m z i p := by
    rw [((trace_time k (m.trans_lt a) z i p).const_mul c).deriv]
    exact (multiply V c (tr_smooth k (m.trans_lt a) i) (chart z p)).symm.le

end Ricci5.BoltTrace
