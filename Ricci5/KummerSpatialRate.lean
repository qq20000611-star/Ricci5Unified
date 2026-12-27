import Ricci5.KummerSpatialGradient

/-! # Directional change of the covariant gradient in fixed coordinate slots -/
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

theorem reg_nabla (d : ContDiffAt ℝ 2 H x) : ContDiffAt ℝ 1 (nabla a H) x := by
  have l : ContDiffAt ℝ 1 H x := d.of_le (by norm_num)
  have m : ContDiffAt ℝ 1 (C a) x := reg_lc (regular_EH ha hx)
  have n : ContDiffAt ℝ 1 (fderiv ℝ H) x := d.fderiv_right (by norm_num)
  apply Mark.linear_smooth
  intro y
  apply Mark.linear_smooth
  intro z
  apply Mark.linear_smooth
  intro w
  simp only [nabla,grad_apply,spatial,Jet.val,Jet.d]
  fun_prop

theorem nabla_deriv (d : ContDiffAt ℝ 2 H x) (v i j k : Space4) :
    fderiv ℝ (nabla a H) x v i j k = gradD (C a x) (DC a x) (spatial H x) v i j k := by
  have s : ContDiffAt ℝ 1 (fderiv ℝ H) x := d.fderiv_right (by norm_num)
  have e := line ((reg_nabla ha hx d).differentiableAt one_ne_zero) v
  have q := line (s.differentiableAt one_ne_zero) v
  have b := line (d.differentiableAt (by norm_num)) v
  have c : HasDerivAt (fun t => C a (ray x v t) i) (DC a x v i) 0 :=
    (regular_EH ha hx).connection v i
  have f := ((evald (evald (evald q i) j) k).sub (evald (b.clm_apply (evald c j)) k)).sub
    ((evald b j).clm_apply (evald c k))
  simp only [ray_zero,_root_.add_apply] at f
  have r := evald (evald (evald e i) j) k
  simp only [nabla,grad_apply,spatial,Jet.val,Jet.d] at r
  rw [r.unique f,gradD_apply]
  simp only [Jet.val,Jet.dd,Jet.d,spatial]
  ring

end Ricci5.Spatial
