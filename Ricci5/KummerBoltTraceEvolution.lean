import Ricci5.KummerBoltTraceObservables

/-! # Velocity and curvature-free evolution of the axial row -/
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

theorem equation (a : t < T) (u : ℝ) (d : Bool) (p : C2) (x y : Tangent) :
    form (AxialRate.velocity (U d) (place t u p)) x y =
      lich frame (spatial (G V) (chart u p)) (B V (chart u p))
        (spatial (tensor (U d) t) (chart u p)) x y := by
  have h := k.product a d u (encode p) (standard 4) x y
  rw [encode.symm_apply_apply] at h
  rw [evaluate,G,chart,Relabel.cylindrical u (BoltFrame.metric_regular k.band _).smooth]
  exact h

theorem axial (a : t < T) (u : ℝ) (d : Bool) (p : C2) (y : Tangent) :
    form (AxialRate.velocity (U d) (place t u p)) axis y =
      rough frame (spatial (G V) (chart u p)) (B V (chart u p))
        (spatial (tensor (U d) t) (chart u p)) axis y := by
  rw [equation k a]
  exact CovariantScalar.axial_rough (BoltFrame.metric_regular k.band) (standard 4) _
    (BoltScalar.flat k.band k.area _ _) _ _

end Ricci5.BoltTrace
