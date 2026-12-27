import Ricci5.KummerIntrinsicPreservation
import Ricci5.KummerIntrinsicClosing

/-! # Reading a moving probe through a C² isometry into the regularized flow -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry Matrix
open scoped ContDiff
variable {g h : MetricField} {F P : Space5 → Space5} {x : Space5}
  {z : ℝ} {u : Space4}

theorem Low.located_slice (c : Low g h F (insertSlice z u)) (b : Tangential g z u) :
    Located g h (insertSlice z u) (F (insertSlice z u)) := by
  have d := c.extension b
  have a (v : Space4) := (extend_slice F z u v).symm
  have j : jac F (insertSlice z u) = jac (extend F z u) (insertSlice z u) := by
    ext p i
    cases i using Fin.cases with
    | zero => exact (extend_axial p (d.differentiableAt (by norm_num))).symm
    | succ i =>
      exact jac_slice p i (c.smooth.differentiableAt (by norm_num))
        (d.differentiableAt (by norm_num)) a
  have m := pull_change (h:=h) d (by rw [extend_slice]; exact c.target) (by rw [← j]; exact c.jac_unit)
  exact ⟨_,_,c.matches m a j,m,extend_slice _ _ _ _⟩

theorem Low.located (c : Low g h F x) (b : Tangential g (x 0) (tailCov x)) :
    Located g h x (F x) := by
  have e : Low g h F (insertSlice (x 0) (tailCov x)) := by rwa [recover]
  simpa only [recover] using e.located_slice b

end Ricci5.Intrinsic
