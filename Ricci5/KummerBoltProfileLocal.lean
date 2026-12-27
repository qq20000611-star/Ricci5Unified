import Ricci5.KummerBoltColumnsNormal
import Ricci5.KummerBoltTensorEuler

/-! # A fixed linear map for each regular point of the model -/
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

def raw (w : OpenChart) := ALE.fromEuler 1 (BoltColumns.point w)
def pos (w : OpenChart) := BoltFrame.point false (raw w)
def e (w : OpenChart) (i : Fin 4) :=
  BoltFrame.vector false (BoltColumns.point w 0) (raw w) (Spatial.unit i)

def mat (w : OpenChart) : ProductAtlas.Fibre →L[ℝ] Mat4 :=
  bundle (fun h => Matrix.of fun i j => CapRead.block h (e w i) (e w j))
    (by intro h g; ext i j; simp) (by intro t h; ext i j; simp)

def map (w : OpenChart) : ProductAtlas.Fibre →L[ℝ] Columns :=
  (BoltColumns.pack (BoltColumns.point w 3)).comp (mat w)

def field (S : Data) (w : OpenChart) := map w (S false (pos w))

variable [FlatShape]

theorem mat_eq (h : BoltFrame.Match (H S)) (w : OpenChart) :
    mat w (S false (pos w)) = matrix S (BoltColumns.point w) :=
  BoltFrame.tensor_agrees one_pos h _ (BoltColumns.mem w) false

theorem field_eq (h : BoltFrame.Match (H S)) :
    field S = BoltColumns.field (matrix S) := by
  funext w
  unfold field map
  rw [ContinuousLinearMap.comp_apply,mat_eq h]
  rfl

omit [FlatShape] in
theorem raw_mem (w : OpenChart) : raw w ∈ chart 0 := ALE.from_mem one_pos (BoltColumns.mem w)

omit [FlatShape] in
theorem raw_cont : Continuous raw :=
  continuous_iff_continuousAt.mpr fun w => (Spatial.from_smooth one_pos (BoltColumns.mem w)).continuousAt.comp
    BoltColumns.cont.continuousAt

omit [FlatShape] in
theorem pos_cont : Continuous pos :=
  continuous_iff_continuousAt.mpr fun w =>
    (BoltFrame.smooth_point (BoltFrame.den_pos (raw_mem w) false).ne').continuousAt.comp raw_cont.continuousAt

theorem e_cont (i : Fin 4) : Continuous (fun w => e w i) := by
  have b : Continuous (fun w => (BoltColumns.point w 0,raw w)) :=
    ((continuous_apply 0).comp BoltColumns.cont).prodMk raw_cont
  exact continuous_iff_continuousAt.mpr fun w =>
    (BoltFrame.smooth_vector (BoltFrame.den_pos (raw_mem w) false).ne'
      (lt_trans one_pos (BoltColumns.mem w).1) (Spatial.unit i)).continuousAt.comp
        (f:=fun v => (BoltColumns.point v 0,raw v)) b.continuousAt

end Ricci5.BoltProfile
