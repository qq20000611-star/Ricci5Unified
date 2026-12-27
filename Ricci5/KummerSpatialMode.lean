import Ricci5.KummerSpatialRealize
import Ricci5.EguchiHansonStationaryEquation

/-! # Smooth period modes in the coordinate bundle and their moving-frame projections -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

def mode (a : ℝ) (v : ALE.Spin) := realize a (tensorMode a v)

theorem mode_symm (a : ℝ) (v : ALE.Spin) (x : Space4) : Mark.Symm (mode a v x) := by
  intro y z
  have e := (tensorMode_symmetric_tracefree a v x).1
  rw [mode,realize_apply,realize_apply,apply,apply,dotProduct_mulVec,←e,vecMul_transpose,e,
    dotProduct_comm]

variable (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem mode_smooth (v : ALE.Spin) : ContDiffAt ℝ ∞ (mode a v) x := by
  apply realize_smooth ha hx
  intro i j
  simp only [tensorMode,Matrix.smul_apply,modeAmplitude,smul_eq_mul]
  exact (contDiffAt_const.div ((contDiffAt_apply ℝ ℝ 0 x).pow 4)
    (pow_ne_zero _ (ha.trans hx.1).ne')).mul contDiffAt_const

theorem project_mode (v : ALE.Spin) : project a (mode a v) =ᶠ[𝓝 x] tensorMode a v :=
  ((isOpen_chart a).eventually_mem hx).mono fun _ m => project_realize ha m _

theorem divergence_mode (v : ALE.Spin) : frameDivergence a (project a (mode a v)) x = 0 := by
  rw [frameDivergence]
  simp_rw [frameNabla_germ a (project_mode ha hx v)]
  exact tensorMode_divergence_free ha hx v

theorem kernel_mode (v : ALE.Spin) :
    tensorLichnerowicz a (project a (mode a v)) x = 0 := by
  rw [Link.lich_germ a (project_mode ha hx v)]
  exact tensorMode_kernel ha hx v

end Ricci5.Spatial
