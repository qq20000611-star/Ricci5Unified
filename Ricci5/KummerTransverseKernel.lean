import Ricci5.KummerTransverseSelect

/-! # Smooth compact radial coefficient kernels including the logarithmic derivative tests -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Transverse

open Kummer.AxisHeat Parametrix AtlasHeat SliceHeat MeasureTheory
open ProductAtlas (Mild)
variable {T α M N C r : ℝ} {z y : Y} {D U : Set Y}
  {ι X : Type} [TopologicalSpace X] {L : Prefixes ι T} {f g : X → ι → Field}
  {x : X} {K S : Set X}

open EguchiHanson EguchiHanson.PeriodForm
open EguchiHanson.AngularForms.FrameJet hiding Field
open Kummer Kummer.CanonicalForm Kummer.Residual BoltFrame
open VolumeRead (opening Profile)
variable {b w : ℝ} {u : Space4} {q : EulerShell} {d : Bool}
  {i j : Fin 4} {p : C2}

open ALE (rad amp Spin)
variable {H : ι → Y → Bool → C2 → Form C2} {B : Field}
  {A : Bool → C2 → Form C2} {Q : Space4 → Mat4}

structure Kernel where
  eval : Fin 4 → Fin 4 → ℝ × ℝ → ℝ
  smooth : ∀ i j x, 0 < x.2 → ContDiffAt ℝ 1 (eval i j) x
  off : ∀ i j x, 0 < x.2 → 4 * opening x.2 < rad x.2 x.1 → eval i j x = 0

section
variable {v : ℝ × ℝ}

theorem smooth_rad (p : 0 < v.2) :
    ContDiffAt ℝ 1 (fun x : ℝ × ℝ => rad x.2 x.1) v := by
  have h : 0 < v.1^2 + v.2^2 := by positivity
  unfold rad
  exact ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt h.ne' |>.sqrt
    (Real.sqrt_pos.mpr h).ne'

theorem smooth_amp (p : 0 < v.2) :
    ContDiffAt ℝ 1 (fun x : ℝ × ℝ => amp x.2 x.1) v :=
  contDiffAt_snd.div ((smooth_rad p).pow 4) (pow_ne_zero _ (ALE.rad_pos p _).ne')

theorem smooth_opening (p : 0 < v.2) :
    ContDiffAt ℝ 1 (fun x : ℝ × ℝ => opening x.2) v :=
  (contDiffAt_snd.sqrt p.ne').sqrt (Real.sqrt_pos.mpr p).ne'

theorem smooth_args (p : 0 < v.2) :
    ContDiffAt ℝ 1 (fun x : ℝ × ℝ => VolumeRead.args x.2 x.1) v :=
  (((contDiffAt_const.mul (smooth_rad p)).div (smooth_opening p))
    (VolumeRead.opening_pos p).ne').prodMk (contDiffAt_snd.mul (smooth_amp p))

end

def profile (L : Profile) : Kernel where
  eval i j x := amp x.2 x.1 * L.coeff i j (VolumeRead.args x.2 x.1)
  smooth i j x p := (smooth_amp p).mul
    (((L.smooth i j).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt.comp x (smooth_args p))
  off i j x p q := by
    rw [L.off,mul_zero]
    exact (lt_div_iff₀ (VolumeRead.opening_pos p)).mpr (by linarith)

end Ricci5.Transverse
