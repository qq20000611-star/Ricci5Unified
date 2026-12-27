import Ricci5.KummerSpatialColumn

/-! # The full covariant Hessian and its trace in the adapted frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

variable (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem project_hessian (d : ContDiffAt ℝ 2 H x) (i j k l : Fin 4) :
    FrameJet.hess a (project a H) x i j k l =
      second a H x (basis a i x) (basis a j x) (basis a k x) (basis a l x) := by
  have e : frameNabla a (project a H) j =ᶠ[𝓝 x] project a (column a H j) := by
    filter_upwards [(isOpen_chart a).eventually_mem hx,d.eventually (by simp)]
      with y m b
    funext s t
    exact project_nabla ha m (b.differentiableAt (by norm_num)) j s t
  rw [FrameJet.hess,frameNabla_germ a e,Matrix.sub_apply,project_nabla ha hx (column_diff ha hx d _),
    column_cov ha hx d]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    project_nabla ha hx (d.differentiableAt (by norm_num)),add_sub_cancel_right]

theorem project_rough {I : Type*} [Fintype I] (f : Frame Space4 I)
    (d : ContDiffAt ℝ 2 H x) (k l : Fin 4) :
    rough f (spatial (G a) x) (B a x) (spatial H x) (basis a k x) (basis a l x) =
      frameRoughLaplacian a (project a H) x k l := by
  rw [Green.lap_same f (orth ha hx),rough,←FrameJet.frame_trace,Matrix.sum_apply]
  simp only [raise ha hx,project_hessian ha hx d]
  rfl

end Ricci5.Spatial
