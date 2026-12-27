import Ricci5.KummerSpatialJacobian

/-! # The metric and period modes obey the full second order jet transformation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

open ALE (fromEuler toEuler eulerJac Spin)
variable {b r : ℝ} {v w : Spin}

variable (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem pull_matrix (M : Mat4) (y z : Space4) :
    form (ALE.inBasis (eulerJac a x) M) y z =
      form M (fderiv ℝ (fromEuler a) x y) (fderiv ℝ (fromEuler a) x z) := by
  rw [jac_eq ha hx,ALE.inBasis,apply,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,
    vecMul_transpose]
  rfl

theorem pull_raw :
    (relabel ha hx).Pulls (spatial (raw (a^2)) (fromEuler a x)) (spatial (G a) x) := by
  have e : Pullback (fromEuler a) (raw (a^2)) (G a) x := by
    filter_upwards [(isOpen_chart a).eventually_mem hx] with y h v w
    rw [G,Function.comp_apply,←ALE.metric_pull ha h,pull_matrix ha h]
    rfl
  exact e.spatial _ (regular_raw (sq_pos_of_pos ha) (ALE.from_mem ha hx)).smooth
    (regular_EH ha hx).smooth _ rfl

theorem pull_mode (v : Spin) :
    (relabel ha hx).Pulls (spatial (rawMode (a^2) v) (fromEuler a x)) (spatial (mode a v) x) := by
  have e : Pullback (fromEuler a) (rawMode (a^2) v) (mode a v) x := by
    filter_upwards [(isOpen_chart a).eventually_mem hx] with y h u w
    rw [mode,realize,←ALE.TT_pull ha h,pull_matrix ha h]
    rfl
  exact e.spatial _ ((smooth_mode (sq_pos_of_pos ha) v).contDiffAt.of_le (by simp))
    ((mode_smooth ha hx v).of_le (by simp)) _ rfl

end Ricci5.Spatial
