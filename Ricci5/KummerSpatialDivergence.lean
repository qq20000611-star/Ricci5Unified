import Ricci5.KummerSpatialKernel

/-! # Coordinate divergence and transverse-traceless identities in an arbitrary dual frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

variable {I : Type*} [Fintype I] (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem div_mode (f : Frame Space4 I) (v : ALE.Spin) (z : Space4) :
    ∑ i, nabla a (mode a v) x (B a x (f.l i)) (f.e i) z = 0 := by
  have d : ContDiffAt ℝ 2 (mode a v) x := (mode_smooth ha hx v).of_le (by simp)
  have s := spatial_sym d (Eventually.of_forall (mode_symm _ _))
  have sym (y z w : Space4) : nabla a (mode a v) x y z w = nabla a (mode a v) x y w z :=
    s.grad_sym (C a x) y z w
  have r : (spatial (G a) x).Metric (B a x) := (regular_EH ha hx).metric
  have e : f.trace (B a x) (nabla a (mode a v) x) = 0 := by
    rw [f.independent (orth ha hx)]
    apply ContinuousLinearMap.ext
    intro w
    rw [←expansion ha hx w,map_sum]
    refine Finset.sum_eq_zero ?_
    intro k _
    rw [map_smul]
    suffices (orth ha hx).trace (B a x) (nabla a (mode a v) x) (basis a k x) = 0 by
      rw [this,smul_zero]
    rw [Frame.trace,_root_.sum_apply]
    simp_rw [fun y z => sym y z (basis a k x)]
    rw [←project_divergence ha hx (d.differentiableAt (by norm_num)),divergence_mode ha hx]
    rfl
  rw [←_root_.sum_apply,f.flip_trace r,e]
  rfl

end Ricci5.Spatial
