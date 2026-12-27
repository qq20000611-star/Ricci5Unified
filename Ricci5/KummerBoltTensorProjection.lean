import Ricci5.KummerBoltTensorEquation
import Ricci5.KummerSpatialLich

/-! # The orthonormal projection and its trace -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltTensor

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open CapLimit (Model axes place)
open BoltFrame (encode)
open Spatial (standard)
open ProductAtlas (J Fibre live value assign)
open AxisHeat (E Field Y)
open AxialRate (velocity first accel)
variable {V : ALE.Spin} {U : Bool → J → AxisHeat.Field}
    {p q : C2} {d : Bool} {x y m : Space4} {t u T M r : ℝ}

variable [FlatShape]

open EguchiHanson.AngularForms EguchiHanson.AngularForms.FrameJet
open BoltFrame (material spherical)
variable {S : Data} {i j : Fin 4}

def pull (S : Data) := CapTest.transform 1 (material (H S))

def matrix (S : Data) := Spatial.project 1 (pull S)

theorem symm (m : x ∈ chart 1) (g : BoltFrame.Match (H S)) :
    Mark.Symm (pull S x) := by
  intro y z
  unfold pull
  rw [BoltFrame.pulled one_pos m g false,BoltFrame.pulled one_pos m g false,
    BoltFrame.expr_apply,BoltFrame.expr_apply]
  exact CapRead.symmetric _ _ _

theorem symmetric (m : x ∈ chart 1) (g : BoltFrame.Match (H S)) :
    Matrix.transpose (matrix S x) = matrix S x := by
  ext i j
  rw [Matrix.transpose_apply,matrix,Spatial.project_apply,Spatial.project_apply,symm m g]
  
variable (k : Model V T M U)
include k

theorem smooth (a : t < T) (u : ℝ) (m : x ∈ chart 1) :
    ContDiffAt ℝ 2 (pull (sectionAt live U t u)) x :=
  CapTest.smooth one_pos m (BoltFrame.material_smooth ((classical k a u).regular false)
    (ALE.from_mem one_pos m))

theorem trace_matrix (a : t < T) (u : ℝ) (m : x ∈ chart 1) :
    Matrix.trace (matrix (sectionAt live U t u) x) = 0 := by
  have h := classical k a u
  have e := Spatial.pull_trace (BoltFrame.metric_jet one_pos m k.band k.area false)
    (BoltFrame.metric_regular k.band _).metric (Spatial.regular_EH one_pos m).metric
    (BoltFrame.field_jet one_pos m k.area h.overlap h.regular false) (Spatial.orth one_pos m)
  rw [(Spatial.orth one_pos m).independent (standard 4) (BoltFrame.sharp V _)] at e
  change (Spatial.orth one_pos m).trace (Spatial.B 1 x) (pull (sectionAt live U t u) x) =
    (standard 4).trace (BoltFrame.sharp V (spherical false 1 x))
      (BoltFrame.expr (H (sectionAt live U t u) false) (spherical false 1 x)) at e
  rw [trace k a,Frame.trace] at e
  simp only [Spatial.raise one_pos m] at e
  exact e

end Ricci5.BoltTensor
