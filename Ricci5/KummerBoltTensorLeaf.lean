import Ricci5.KummerBoltTensorHorizontal
import Ricci5.KummerRelabelAxis

/-! # Tangential jets and the trace constraint on the four-dimensional leaf -/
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
variable {V : ALE.Spin} {U : Bool → J → Field}
    {p q : C2} {d : Bool} {x y m : Space4} {t u T M r : ℝ}

variable [FlatShape]

variable (k : Model V T M U)
include k

theorem leaf (a : t < T) (u : ℝ) (d : Bool) (m : Space4) :
    (spatial (CapLimit.tensor (U d) t) (u,m)).leaf =
      spatial (BoltFrame.expr (H (sectionAt live U t u) d)) m := by
  apply Relabel.leaf (k.tensor_smooth a d).contDiffAt
    (BoltFrame.expr_smooth ((classical k a u).regular d)).contDiffAt
  refine Eventually.of_forall fun y i j => ?_
  rw [CapLimit.tensor_at]
  rfl

theorem twice (a : t < T) (u : ℝ) (d : Bool) (m x y : Space4) :
    (spatial (CapLimit.tensor (U d) t) (u,m)).dd axis axis (up x) (up y) =
      BoltFrame.expr (H (sectionAt accel U t u) d) m x y := by
  apply Relabel.second_axis (a:=fun r => BoltFrame.expr (H (sectionAt live U t r) d) m x y)
    (b:=fun r => BoltFrame.expr (H (sectionAt first U t r) d) m x y)
    (k.tensor_smooth a d).contDiffAt
  · refine Eventually.of_forall fun v => ?_
    rw [CapLimit.tensor_at]
    rfl
  · intro v
    exact evald (evald (CapRead.block.hasFDerivAt.comp_hasDerivAt v
      (k.dz a v d (encode.symm m))) (encode.symm x)) (encode.symm y)
  · exact evald (evald (CapRead.block.hasFDerivAt.comp_hasDerivAt u
      (k.dzz a u d (encode.symm m))) (encode.symm x)) (encode.symm y)

theorem trace (a : t < T) (u : ℝ) (d : Bool) (m : Space4) :
    (standard 4).trace (BoltFrame.sharp V m) (BoltFrame.expr (H (sectionAt live U t u) d) m) = 0 := by
  obtain ⟨p,rfl⟩ := encode.surjective m
  have l := BoltTrace.traceless k a u d p
  change (standard 4).axial.trace (sharpBlock 1 (BoltFrame.sharp V (encode p)))
    (CapLimit.tensor (U d) t (BoltTrace.chart u p)) = 0 at l
  rw [Frame.trace_axial,BoltTrace.row_zero k a,zero_apply,smul_zero,zero_add] at l
  simp only [BoltTrace.chart,CapLimit.tensor_at] at l
  exact l

end Ricci5.BoltTensor
