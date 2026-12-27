import Ricci5.KummerTransverseKernel

/-! # The annular Green commutator is another smooth radial coefficient kernel -/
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

open EguchiHanson.AngularForms EguchiHanson.AngularForms.RadialTest
open Kummer.Radial

theorem error_smooth {v : ℝ × ℝ} {R : ℝ × ℝ → ℝ} (p : 0 < v.2)
    (s : ContDiffAt ℝ 1 R v) (l : 0 < R v) :
    ContDiffAt ℝ 1 (fun x => errorFactor (Real.sqrt x.2) (R x) (rad x.2 x.1)) v := by
  have u : ContDiff ℝ 3 cutoff := cutoff_smooth.of_le (by simp)
  have q : ContDiff ℝ 2 (deriv cutoff) := ContDiff.deriv' (by convert u using 1; norm_num)
  have j : ContDiff ℝ 1 (deriv (deriv cutoff)) := ContDiff.deriv' (by convert q using 1; norm_num)
  have r := smooth_rad p
  have a : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => Real.sqrt x.2) v := contDiffAt_snd.sqrt p.ne'
  have t := ((contDiffAt_const (c:=2)).mul r).div s l.ne'
  have d := ((q.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).contDiffAt.comp v t)
  have dd := j.contDiffAt.comp v t
  have e := a.div r (ALE.rad_pos p _).ne'
  have o := (contDiffAt_const (c:=2)).div s l.ne'
  exact ((contDiffAt_const.sub (e.pow 4)).mul (dd.mul (o.pow 2))).add
    ((((contDiffAt_const.mul (e.pow 4)).sub contDiffAt_const).mul (d.mul o)).div
      r (ALE.rad_pos p _).ne')

theorem flux_smooth {v : ℝ × ℝ} (p : 0 < v.2) :
    ContDiffAt ℝ 1
      (fun x : ℝ × ℝ => ExactCut.flux (Real.sqrt x.2) (opening x.2) (rad x.2 x.1)) v := by
  have q := VolumeRead.opening_pos p
  have e := smooth_opening p
  exact (((error_smooth p e q).div_const _).add (contDiffAt_const.mul
    (error_smooth p (contDiffAt_const.mul e) (mul_pos (by norm_num) q)))).add
    (contDiffAt_const.mul (error_smooth p (contDiffAt_const.mul e) (mul_pos (by norm_num) q)))

def leak (v : Spin) : Kernel where
  eval i j x := ExactCut.flux (Real.sqrt x.2) (opening x.2) (rad x.2 x.1) *
    amp x.2 x.1 * modeMatrix v i j
  smooth _ _ _ p := ((flux_smooth p).mul (smooth_amp p)).mul contDiffAt_const
  off _ _ _ p q := by
    rw [ExactCut.flux_off (VolumeRead.opening_pos p) (fun h => not_le.mpr q h.2),
      zero_mul,zero_mul]

end Ricci5.Transverse
