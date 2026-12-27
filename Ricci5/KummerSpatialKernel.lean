import Ricci5.KummerSpatialLinearForm

/-! # Coordinate principal and Lichnerowicz kernels for all three period directions -/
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

theorem vanish {M : Form Space4} (h : ∀ i j, M (basis a i x) (basis a j x) = 0) :
    M = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [←expansion ha hx v,←expansion ha hx w]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,h,smul_zero,
    Finset.sum_const_zero,_root_.zero_apply]

theorem principal_mode (f : Frame Space4 I) (v : ALE.Spin) :
    operator f (second a (mode a v) x) (B a x) = 0 := by
  apply vanish ha hx
  intro i j
  have d := (mode_smooth ha hx v).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)
  have s : ∀ᶠ y in 𝓝 x, Mark.Symm (mode a v y) := Eventually.of_forall (mode_symm _ _)
  rw [operator_apply,principal_lich ha hx f d s,kernel_mode ha hx]
  simp

theorem lich_mode (f : Frame Space4 I) (v : ALE.Spin) (y z : Space4) :
    lich f (spatial (G a) x) (B a x) (spatial (mode a v) x) y z = 0 := by
  have m : (spatial (G a) x).Metric (B a x) := (regular_EH ha hx).metric
  have s := spatial_sym ((mode_smooth ha hx v).of_le (by simp))
    (Eventually.of_forall (mode_symm _ _))
  rw [←neg_eq_zero,←principal_eq f m s]
  change Kummer.Residual.principal f (second a (mode a v) x) (B a x) y z = _
  rw [←operator_apply,principal_mode ha hx]
  rfl

theorem trace_mode (f : Frame Space4 I) (v : ALE.Spin) :
    f.trace (B a x) (mode a v x) = 0 := by
  rw [f.independent (orth ha hx),Frame.trace]
  simp only [raise ha hx]
  change (project a (mode a v) x).trace = 0
  rw [(project_mode ha hx v).self_of_nhds]
  exact (tensorMode_symmetric_tracefree a v x).2

end Ricci5.Spatial
