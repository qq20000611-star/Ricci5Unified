import Ricci5.KummerSpatialAdapted

/-! # Levi-Civita transport equation for the adapted coframe -/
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

theorem θ_diff : DifferentiableAt ℝ (θ a) x :=
  mv_diff (g:=co a) (adapted_differentiable ha hx.1)

theorem transport_unit (i j : Fin 4) :
    θ a x (C a x (unit i) (unit j)) = fderiv ℝ (θ a) x (unit i) (unit j) +
      multiply (conn a i x) (θ a x (unit j)) := by
  funext b
  rw [Pi.add_apply,θ,mv_derivative (g:=co a) (adapted_differentiable ha hx.1)]
  simp only [Function.comp_apply]
  rw [show multiply (co a x) (unit j) = fun i => co a x i j from funext (multiply_unit _ _)]
  simp only [multiply_apply,mulVec,dotProduct,C,G,B,
    gamma (regular_EH ha hx),FrameJet.conn_eq]
  exact adapted_christoffel ha hx b i j

theorem transport_column (i : Fin 4) (y : Space4) :
    θ a x (C a x (unit i) y) = fderiv ℝ (θ a) x (unit i) y +
      multiply (conn a i x) (θ a x y) := by
  rw [←expand y]
  simp only [map_sum,map_smul,transport_unit ha hx,smul_add,Finset.sum_add_distrib]

theorem transport_frame (i : Fin 4) (y : Space4) :
    θ a x (C a x (basis a i x) y) = fderiv ℝ (θ a) x (basis a i x) y +
      multiply (frameConnection a (x 0) i) (θ a x y) := by
  have k : ∀ v : Space4, multiply (frameConnection a (x 0) i) v =
      ∑ j, basis a i x j • multiply (conn a j x) v := by
    intro v
    rw [←frameConnection_chart ha hx]
    simp only [multiply_apply,sum_mulVec,smul_mulVec,FrameJet.conn,basis]
  rw [←expand (basis a i x),k]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,transport_column ha hx,
    smul_add,Finset.sum_add_distrib]

end Ricci5.Spatial
