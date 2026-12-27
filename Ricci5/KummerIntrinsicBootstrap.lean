import Ricci5.KummerIntrinsicFrame
import Ricci5.KummerIntrinsicTangential

/-! # Third tangential derivative of a twice differentiable spatial isometry -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Intrinsic

open EguchiHanson LocalMetric AdaptedGeometry Matrix
open scoped ContDiff
variable {g h : MetricField} {F P : Space5 → Space5} {x : Space5}
  {z : ℝ} {u : Space4}

theorem Low.jac_two (c : Low g h F (insertSlice z u)) (b : Tangential g z u)
    (j : Fin 4) (p : Index5) :
    ContDiffAt ℝ 2 (fun v => jac F (insertSlice z v) p j.succ) u := by
  have d := (insertSlice_smooth (d:=4) z).contDiffAt (x:=u) |>.of_le
    (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have e := (insertSlice_smooth z).continuous.continuousAt.eventually c.near
  have J (r s : Index5) := (jac_one c.smooth r s).comp u d
  refine raise (n:=1) ((J p j.succ).eventually (by norm_num) |>.mono fun _ y =>
    y.differentiableAt (by norm_num)) ?_
  intro i
  have A : ContDiffAt ℝ 1 (fun v =>
      (jac F (insertSlice z v) * connectionMatrix g i.succ (insertSlice z v)) p j.succ) u := by
    simp only [Matrix.mul_apply, connectionMatrix]
    exact ContDiffAt.sum fun l _ => (J p l).mul (c.gamma b i j l)
  have B : ContDiffAt ℝ 1 (fun v =>
      (pulledConnection F h i.succ (insertSlice z v) * jac F (insertSlice z v)) p j.succ) u := by
    simp only [Matrix.mul_apply, pulledConnection, LocalMetric.along_apply, connectionMatrix]
    exact ContDiffAt.sum fun l _ => (ContDiffAt.sum fun r _ => (J r i.succ).mul
      (((gamma_one c.target p r l).comp _ (c.smooth.of_le (by norm_num))).comp _ d)).mul
        (J l j.succ)
  apply (A.sub B).congr_of_eventuallyEq
  filter_upwards [e] with v hv
  rw [partial_slice ((jac_one hv.smooth p j.succ).differentiableAt (by norm_num)),
    hv.connection, frameDerivative, Matrix.add_apply, add_sub_cancel_right]
  rfl

theorem Low.fibre (c : Low g h F (insertSlice z u)) (b : Tangential g z u) :
    ContDiffAt ℝ 3 (fun v => F (insertSlice z v)) u := by
  have e := (insertSlice_smooth z).continuous.continuousAt.eventually c.near
  apply contDiffAt_pi.mpr
  intro p
  have f := (contDiffAt_pi.mp c.smooth p).comp u (insertSlice_smooth z).contDiffAt
  refine raise (n:=2) ((f.eventually (by norm_num)).mono fun _ y =>
    y.differentiableAt (by norm_num)) ?_
  intro i
  apply (c.jac_two b i p).congr_of_eventuallyEq
  filter_upwards [e] with v hv
  exact partial_slice ((contDiffAt_pi.mp hv.smooth p).differentiableAt (by norm_num)) i

end Ricci5.Intrinsic
