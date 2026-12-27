import Ricci5.KummerSpatialNatural

/-! # The stationary squared-radius chart, its metric and the three transverse modes -/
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

def raw (b : ℝ) := form ∘ ALE.sym b
def raiseRaw (b : ℝ) := sharp ∘ ALE.sym b
def rawMode (b : ℝ) (v : Spin) := form ∘ ALE.TT b v

theorem definite (hb : 0 < b) (hx : x ∈ chart 0) : (ALE.sym b x).PosDef := by
  have p := PosDef.conjTranspose_mul_self (ALE.E b x)
    (mulVec_injective_of_det_ne_zero (isUnit_iff_ne_zero.mp (ALE.E_invert hb hx)))
  simpa [ALE.sym] using p

theorem smooth_raw (hb : 0 < b) : ContDiff ℝ ∞ (raw b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  apply smooth
  intro i j
  simp only [ALE.sym,Matrix.mul_apply,Matrix.transpose_apply]
  exact ContDiffAt.sum fun k _ => (ALE.E_smooth hb k i).contDiffAt.mul
    (ALE.E_smooth hb k j).contDiffAt

theorem smooth_mode (hb : 0 < b) (v : Spin) : ContDiff ℝ ∞ (rawMode b v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  apply smooth
  intro i j
  simp only [ALE.TT,ALE.inBasis,Matrix.mul_apply,Matrix.transpose_apply,ALE.mode,
    Matrix.smul_apply,smul_eq_mul]
  have d : ContDiff ℝ ∞ (fun z : Space4 => ALE.amp b (z 0)) := by
    unfold ALE.amp ALE.rad
    fun_prop (disch := intros; positivity)
  exact ContDiffAt.sum fun k _ => (ContDiffAt.sum fun l _ =>
    (ALE.E_smooth hb l i).contDiffAt.mul (d.contDiffAt.mul contDiffAt_const)).mul
      (ALE.E_smooth hb k j).contDiffAt

theorem regular_raw (hb : 0 < b) (hx : x ∈ chart 0) : Regular (raw b) (raiseRaw b) x := by
  have m : ∀ᶠ y in 𝓝 x, (ALE.sym b y).PosDef :=
    ((isOpen_chart _).eventually_mem hx).mono fun _ h => definite hb h
  exact ⟨(smooth_raw hb).contDiffAt.of_le (by simp),m.mono fun _ h => dual h,
    m.mono fun _ h => symm h,positive m.self_of_nhds⟩

end Ricci5.Spatial
