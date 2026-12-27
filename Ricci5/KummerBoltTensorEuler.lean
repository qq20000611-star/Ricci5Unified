import Ricci5.KummerBoltTensorProjection

/-! # The full pointwise Lichnerowicz equation in Euler frames -/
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

variable (k : Model V T M U)
include k

theorem euler_eq (a : t < T) (u : ℝ) (h : x ∈ chart 1) :
    tensorLichnerowicz 1 (matrix (sectionAt live U t u)) x =
      matrix (sectionAt velocity U t u) x - matrix (sectionAt accel U t u) x := by
  have e := classical k a u
  have l := Spatial.pull_lich (BoltFrame.metric_jet one_pos h k.band k.area false)
    (BoltFrame.metric_regular k.band _).metric (Spatial.regular_EH one_pos h).metric
    (BoltFrame.field_jet one_pos h k.area e.overlap e.regular false) (standard 4)
  ext i j
  unfold matrix
  rw [←Spatial.project_lich one_pos h (standard 4) (smooth k a u h) (symm h e.overlap),
    Matrix.sub_apply,Spatial.project_apply,Spatial.project_apply]
  unfold pull
  refine (l (Spatial.basis 1 i x) (Spatial.basis 1 j x)).trans ?_
  rw [four k a,BoltFrame.pulled one_pos h (temporal k a u) false,
    BoltFrame.pulled one_pos h (axial k a u) false]
  rfl

end Ricci5.BoltTensor
