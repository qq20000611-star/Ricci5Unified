import Ricci5.KummerBoltProfileLocal

/-! # Full normal regularity and the undifferentiated heat slice -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltProfile

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open CapLimit (Model axes place)
open BoltFrame (encode)
open Spatial (standard)
open ProductAtlas (J live value assign)
open AxisHeat (E Y)
open AxialRate (velocity first accel)
variable {V : ALE.Spin} {U : Bool → J → AxisHeat.Field}
    {p q : C2} {d : Bool} {x y m : Space4} {t u T M r : ℝ}
open EguchiHanson.AngularForms EguchiHanson.AngularForms.FrameJet
open EguchiHanson.Link PeriodForm PeriodMoments.QuaternionFrame
open BoltTensor (Data sectionAt H matrix)
open scoped Matrix.Norms.Elementwise
variable {S : Data} {i j : Fin 4} {w : OpenChart}
    {D : (J → AxisHeat.Field) → Y → ProductAtlas.Fibre}

variable [FlatShape]

variable (k : Model V T M U)
include k

theorem regular (a : t < T) (u : ℝ) : Nonempty (NormalTensor 1 (matrix (sectionAt live U t u))) := by
  have n := ((BoltTensor.classical k a u).deck k.band).1
  have e : Mark.scale V = 1 := by
    unfold Mark.scale
    rw [k.unit,Real.sqrt_one]
  rw [e] at n
  exact n

def slice (a : t < T) (u : ℝ) :
    HeatSlice one_pos 1 (field (sectionAt live U t u))
      (field (sectionAt velocity U t u)) (field (sectionAt accel U t u)) := by
  have b := (BoltTensor.classical k a u).overlap
  rw [field_eq b,field_eq (BoltTensor.temporal k a u),field_eq (BoltTensor.axial k a u)]
  exact BoltColumns.heat (regular k a u).some
    (fun _ h => BoltTensor.symmetric h b) (fun _ h => BoltTensor.trace_matrix k a u h)
    (fun _ h => BoltTensor.euler_eq k a u h)

end Ricci5.BoltProfile
