import Ricci5.KummerBoltProfileContinuity
import Ricci5.KummerBoltProfileRates
import Ricci5.KummerBoltProfileSlice
import Ricci5.KummerKatoMoment

/-! # The pointwise ancient tensor flow with arbitrary terminal slice -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltProfile

set_option synthInstance.maxHeartbeats 160000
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

def flow (a : t < T) : PointHeat one_pos 1 0 where
  val s z := field (sectionAt live U (s+t) z)
  time s z := field (sectionAt velocity U (s+t) z)
  axial s z := field (sectionAt first U (s+t) z)
  axial₂ s z := field (sectionAt accel U (s+t) z)
  con _ b z := con k ((add_le_of_nonpos_left b).trans_lt a) z
  ct _ b z := ct k ((add_le_of_nonpos_left b).trans_lt a) z
  cz _ b z := cz k ((add_le_of_nonpos_left b).trans_lt a) z
  czz _ b z := czz k ((add_le_of_nonpos_left b).trans_lt a) z
  dt _ b z w := (shift k a b z w).hasDerivWithinAt
  dz _ b z w := dz k ((add_le_of_nonpos_left b).trans_lt a) z w
  dzz _ b z w := dzz k ((add_le_of_nonpos_left b).trans_lt a) z w
  slice _ b z := slice k ((add_le_of_nonpos_left b).trans_lt a) z

theorem terminal (a : t < T) (u : ℝ) :
    (flow k a).val 0 u = field (sectionAt live U t u) := by
  change field (sectionAt live U (0+t) u) = _
  rw [zero_add]

end Ricci5.BoltProfile
