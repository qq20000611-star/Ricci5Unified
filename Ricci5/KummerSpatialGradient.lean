import Ricci5.KummerSpatialProject

/-! # Component formula for the first covariant derivative and transverse divergence -/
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

theorem project_nabla (d : DifferentiableAt ℝ H x) (i j k : Fin 4) :
    frameNabla a (project a H) i x j k =
      nabla a H x (basis a i x) (basis a j x) (basis a k x) := by
  have e := frame_terms a H x i j k
  rw [frameNabla,Matrix.sub_apply,Matrix.add_apply,Matrix.of_apply,project_rate ha hx d,e.1,e.2,
    ←connection ha hx,←connection ha hx,nabla,grad_apply]
  simp only [basis,spatial,Jet.d,Jet.val,map_add,_root_.add_apply]
  ring

theorem project_divergence (d : DifferentiableAt ℝ H x) (k : Fin 4) :
    frameDivergence a (project a H) x k =
      ∑ i, nabla a H x ((orth ha hx).e i) (basis a k x) (B a x ((orth ha hx).l i)) := by
  simp only [frameDivergence,Finset.sum_apply,mulVec_single_one,Matrix.col,Matrix.transpose_apply,
    project_nabla ha hx d,raise ha hx]
  rfl

end Ricci5.Spatial
