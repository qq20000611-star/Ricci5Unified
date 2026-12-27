import Ricci5.KummerSpatialMoving

/-! # Tensor components in the orthonormal frame and their actual derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

def project (a : ℝ) (H : Space4 → Form Space4) (x : Space4) :=
  Matrix.of fun i j => H x (basis a i x) (basis a j x)

theorem project_apply (a : ℝ) (H : Space4 → Form Space4) (x : Space4) (i j : Fin 4) :
    project a H x i j = H x (basis a i x) (basis a j x) := rfl

def nabla (a : ℝ) (H : Space4 → Form Space4) (x : Space4) :=
  grad (C a x) (spatial H x)

variable (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem project_rate (d : DifferentiableAt ℝ H x) (i j : Fin 4) (v : Space4) :
    fderiv ℝ (fun y => project a H y i j) x v =
      fderiv ℝ H x v (basis a i x) (basis a j x) +
      H x (fderiv ℝ (basis a i) x v) (basis a j x) +
      H x (basis a i x) (fderiv ℝ (basis a j) x v) := by
  have e (i : Fin 4) : DifferentiableAt ℝ (basis a i) x := direction_diff ha hx i
  have b := (d.clm_apply (e i)).clm_apply (e j)
  have w := ((line d v).clm_apply (line (e i) v)).clm_apply (line (e j) v)
  simp only [ray_zero,_root_.add_apply] at w
  exact (line b v).unique w

omit ha hx in
theorem frame_terms (a : ℝ) (H : Space4 → Form Space4) (x : Space4) (i j k : Fin 4) :
    (frameConnection a (x 0) i * project a H x) j k =
      -H x (∑ l, frameConnection a (x 0) i l j • basis a l x) (basis a k x) ∧
    (project a H x * frameConnection a (x 0) i) j k =
      H x (basis a j x) (∑ l, frameConnection a (x 0) i l k • basis a l x) := by
  have e (l : Fin 4) : frameConnection a (x 0) i j l = -frameConnection a (x 0) i l j :=
    congrArg (fun A : Mat4 => A l j) (frame_skew a (x 0) i)
  constructor
  · simp only [mul_apply,project_apply,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,
      smul_eq_mul,e,neg_mul,Finset.sum_neg_distrib]
  · simp only [mul_apply,project_apply,map_sum,map_smul,smul_eq_mul,mul_comm]

end Ricci5.Spatial
