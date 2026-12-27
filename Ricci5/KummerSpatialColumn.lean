import Ricci5.KummerSpatialRate

/-! # Differentiation along a moving direction adds exactly its connection term -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

def column (a : ℝ) (H : Space4 → Form Space4) (j : Fin 4) (x : Space4) :=
  nabla a H x (basis a j x)

def second (a : ℝ) (H : Space4 → Form Space4) (x : Space4) :=
  hess (C a x) (DC a x) (spatial H x)

variable (ha : 0 < a) (hx : x ∈ chart a) (d : ContDiffAt ℝ 2 H x)
include ha hx d

theorem column_diff (j : Fin 4) : DifferentiableAt ℝ (column a H j) x :=
  ((reg_nabla ha hx d).differentiableAt one_ne_zero).clm_apply (direction_diff ha hx j)

theorem column_deriv (j : Fin 4) (v : Space4) :
    fderiv ℝ (column a H j) x v = fderiv ℝ (nabla a H) x v (basis a j x) +
      nabla a H x (fderiv ℝ (basis a j) x v) := by
  have u := (line ((reg_nabla ha hx d).differentiableAt one_ne_zero) v).clm_apply
    (line (show DifferentiableAt ℝ (basis a j) x from direction_diff ha hx j) v)
  simp only [ray_zero] at u
  exact (line (column_diff ha hx d j) v).unique u

theorem column_cov (i j : Fin 4) (y z : Space4) :
    nabla a (column a H j) x (basis a i x) y z =
      second a H x (basis a i x) (basis a j x) y z +
      ∑ k, frameConnection a (x 0) i k j * nabla a H x (basis a k x) y z := by
  have r : (∑ k, frameConnection a (x 0) i k j * nabla a H x (basis a k x) y z) =
      nabla a H x (fderiv ℝ (basis a j) x (basis a i x) + C a x (basis a i x) (basis a j x)) y z := by
    rw [connection ha hx]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  rw [r,second,hess_apply,map_add,_root_.add_apply,_root_.add_apply]
  unfold nabla
  rw [grad_apply]
  change fderiv ℝ (column a H j) x _ y z - column a H j x _ z - column a H j x y _ = _
  rw [column_deriv ha hx d,_root_.add_apply,_root_.add_apply,nabla_deriv ha hx d]
  unfold column nabla
  ring

end Ricci5.Spatial
