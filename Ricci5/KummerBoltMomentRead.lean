import Ricci5.KummerBoltMomentVector
import Ricci5.KummerCapReadMatch

/-! # Identifying the actual cap reading with the rescaled matrix -/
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

variable [FlatShape] {U : ProductAtlas.Tensor}

def data (a : ℝ) (b : Tip) (U : ProductAtlas.Tensor) (t u : ℝ) : BoltTensor.Data :=
  fun d => Reframe.record a b d U t u

def model (a : ℝ) (H : Bool → C2 → Form C2) (w : OpenChart) :=
  CapTest.frame a (BoltFrame.material H) (loc a w)

theorem affine (h : 0 < a) (l : BoltFrame.Match H) (w : OpenChart) (i j : Fin 4) :
    model a H w i j = H false (CapScale.dilate a (pos w))
      (BoltFrame.vector false (loc a w 0) (ALE.fromEuler a (loc a w)) (Spatial.unit i))
      (BoltFrame.vector false (loc a w 0) (ALE.fromEuler a (loc a w)) (Spatial.unit j)) := by
  have m := loc_chart h w
  have c := BoltFrame.tensor_agrees h l _ m false
  rw [CapTest.coordinates h m] at c
  unfold model
  rw [←c]
  have d : BoltFrame.point false (ALE.fromEuler a (loc a w)) = CapScale.dilate a (pos w) := by
    rw [from_loc,scaled]
    rfl
  simp only [BoltFrame.inspect,BoltFrame.tensor,Matrix.of_apply,d]

theorem read (h : 0 < a) (s : Collar.Fits S) (b : Tip) (U : ProductAtlas.Tensor)
    (t u : ℝ) (w : OpenChart) :
    model a (CapRead.field S b U t u) w =
      CapRead.keep S (CapScale.dilate a (pos w)) •
        BoltProfile.mat w (data a b U t u false (pos w)) := by
  ext i j
  rw [affine h (CapRead.overlap s _ _ _ _),CapRead.field,CapRead.get,Matrix.smul_apply]
  simp only [_root_.smul_apply,CapRead.block_eq,embed h]
  change _ = _ • CapRead.block (Reframe.record a b false U t u (pos w)) (e w i) (e w j)
  rw [CapRead.block_eq,Reframe.record,ProductAtlas.assign_value]
  rfl

end Ricci5.BoltMoment
