import Ricci5.KummerBoltMomentRead
import Ricci5.EguchiHansonTestGraph

/-! # The exact kernel pairing on the physical end -/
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

def mask (a : ℝ) := ExactCut.mask (VolumeRead.opening (a^2))

def probe (a g : ℝ) (H : Bool → C2 → Form C2) (w : OpenChart) :=
  (g * mask a (distanceR a w)) • BoltColumns.pack (point w 3) (model a H w)

def integrand (a g : ℝ) (H : Bool → C2 → Form C2) (m : Fin 3) (w : OpenChart) :=
  ⟪modeField 1 m w,probe a g H w⟫

theorem pair (h : 0 < a) (l : y ∈ regularBox a) (g : ℝ) (H : Bool → C2 → Form C2)
    (m : Fin 3) :
    integrand a g H m (toOpen h y) =
      (g * a^2) * CapTest.tested a (mask a) (signedAxis m) (CapTest.frame a (BoltFrame.material H)) y := by
  have z : point (toOpen h y) 3 = y.2.2.2 := by
    change (toOpen h y).val.2.2.2 = _
    rw [toOpen_eq h l]
    rfl
  rw [integrand,probe,real_inner_smul_right,←adapted_inner y.2.2.2,←mode_scale h,
    ShellTests.pull_mode h m l,z,BoltColumns.unpack,scale_contract,model,loc_open h l,distanceR_pull h l,
    CapTest.tested]
  ring

theorem integral (h : 0 < a) (m : Fin 3) (c : Continuous (probe a g H)) :
    (∫ w, integrand a g H m w ∂chartVol one_pos) =
      (a^4)⁻¹ * ((g * a^2) *
        CapTest.mass a (mask a) (signedAxis m) (CapTest.frame a (BoltFrame.material H))) := by
  have b : Continuous (integrand a g H m) := (mode_cont one_pos m).inner c
  rw [←normalized_integral h one_pos,chartVol,integral_map (toOpen_meas h).aemeasurable
    b.aestronglyMeasurable,CapTest.mass]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_box h] with y l
  exact pair h l _ _ m

end Ricci5.BoltMoment
