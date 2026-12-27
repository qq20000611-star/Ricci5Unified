import Ricci5.KummerBoltTraceTrace

/-! # The full axial contraction satisfies the scalar heat inequality -/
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

variable (k : Model V T M U)
include k

theorem sq_time (a : t < T) (u : ℝ) (d : Bool) (p : C2) :
    HasDerivAt (fun r => sq V U r u d p)
      (2 * form (AxialRate.velocity (U d) (place t u p)) axis
        (B V (chart u p) (tensor (U d) t (chart u p) axis))) t := by
  let w := chart u p
  let A := form (AxialRate.velocity (U d) (place t u p)) axis
  have l := evald (rate k a u d p) axis
  have r := (B V w).hasFDerivAt.comp_hasDerivAt t l
  have v := l.clm_apply r
  refine v.congr_deriv ?_
  change A (B V w (tensor (U d) t w axis)) + tensor (U d) t w axis (B V w A) = _
  rw [(regular k.band w).metric.dual _ A,←two_mul]

theorem sq_law (a : t < T) (u : ℝ) (d : Bool) (p : C2) :
    deriv (fun r => sq V U r u d p) t ≤
      BoltHeat.diffusion V (BoltHeat.view (sq V U) t d) (chart u p) := by
  rw [(sq_time k a u d p).deriv,axial k a,view_sq]
  exact CovariantScalar.bochner frame (regular k.band) (k.tensor_smooth a d)
    (CovariantScalar.parallel (BoltFrame.metric_regular k.band)) _

theorem sq_heat (a : r < T) : BoltHeat.Subheat V r (sq V U) where
  band := k.band
  unit := k.area
  continuous := sq_cont k a
  glue _ m := sq_glue k (m.trans_lt a)
  time _ m u d p := (sq_time k (m.trans_lt a) u d p).differentiableAt
  smooth _ m d := by
    rw [view_sq]
    exact CovariantScalar.norm_regular (dual k) (k.tensor_smooth (m.trans_lt a) d) axis
  pde _ m := sq_law k (m.trans_lt a)

end Ricci5.BoltTrace
