import Ricci5.KummerBoltTraceContinuity
import Ricci5.KummerBoltTraceEvolution

/-! # The complete metric trace is an ancient scalar heat solution -/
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

theorem trace_time (a : t < T) (u : ℝ) (d : Bool) (p : C2) :
    HasDerivAt (fun r => tr V U r u d p)
      (BoltHeat.diffusion V (BoltHeat.view (tr V U) t d) (chart u p)) t := by
  have l := rate k a u d p
  have e (i) := evald (evald l (frame.e i)) (B V (chart u p) (frame.l i))
  have v := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => e i)
  have sy (w x y : Tangent) : tensor (U d) t w x y = tensor (U d) t w y x := by
    rw [CapLimit.tensor_at,CapLimit.tensor_at,ProductAtlas.value_sym]
  rw [view_tr]
  change HasDerivAt _ (lap frame (G V) (B V)
    (CovariantScalar.trace frame (B V) (tensor (U d) t)) (chart u p)) _
  rw [CovariantScalar.heat_trace frame (regular k.band) (k.tensor_smooth a d) sy]
  simp only [equation k a] at v
  exact v

theorem tr_smooth (a : t < T) (d : Bool) :
    ContDiff ℝ 2 (BoltHeat.view (tr V U) t d) := by
  rw [view_tr]
  exact CovariantScalar.regular frame (dual k) (k.tensor_smooth a d)

end Ricci5.BoltTrace
