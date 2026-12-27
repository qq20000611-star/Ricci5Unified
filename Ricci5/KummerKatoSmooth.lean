import Ricci5.KummerKatoFlow

/-! # Smooth dependence of the scalar current on the lifted first jet -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

open ShellTests

def normalSpeed (s : ℝ) := s*smoothDisc 1 s/(normalR 1 s)^2

theorem smooth_probe (n : ℕ) :
    ContDiff ℝ 1 (fun s => probe n (normalR 1 s)) ∧
    ContDiff ℝ 1 (fun s => probeD n (normalR 1 s) * normalSpeed s) := by
  have hn : ContDiff ℝ 1 (normalR 1) := by unfold normalR; fun_prop
  have u : ContDiff ℝ 1 (fun s => 2*normalR 1 s/(2*unit n)) := by fun_prop
  have hd : ContDiff ℝ 1 (fun s => cut (2*unit n) (normalR 1 s)) :=
    (cutoff_two.of_le (by norm_num : (1:WithTop ℕ∞)≤2)).comp u
  have d : ContDiff ℝ 1 (deriv Ricci5.Kummer.Radial.cutoff) := ContDiff.deriv' (by simpa using! cutoff_two)
  have k : ContDiff ℝ 1 (fun s => cutD (2*unit n) (normalR 1 s)) := (d.comp u).mul contDiff_const
  have q : ContDiff ℝ 1 (fun s => 1/(normalR 1 s)^2) :=
    contDiff_const.div (hn.pow 2) (fun s => pow_ne_zero _ (normalR_ne one_pos s))
  exact ⟨hd.mul q,((k.sub ((contDiff_const.mul hd).div hn (normalR_ne one_pos))).mul q).mul
    (speed_lift one_pos)⟩

theorem smooth_pair (h : NormalMatrix 1 H 2) (b : NormalMatrix 1 P n) (hn : 1 ≤ n) :
    ContDiff ℝ 1 (fun z => contract (h.val z) (b.val z)) := by
  have d (i j : Fin 4) : ContDiff ℝ 1 (fun z => h.val z i j) := (h.smooth i j).of_le (by norm_num)
  have e (i j : Fin 4) : ContDiff ℝ 1 (fun z => b.val z i j) := (b.smooth i j).of_le (by exact_mod_cast hn)
  unfold contract colDot
  fun_prop

theorem smooth_root (h : NormalMatrix 1 H 2) (p : 0 < ε) :
    ContDiff ℝ 1 (value h.val ε) ∧ ContDiff ℝ 1 (slope ∘ weight h.val ε) := by
  have d : ContDiff ℝ 1 (weight h.val ε) := (smooth_pair h h (by decide)).add contDiff_const
  have r : ContDiff ℝ 1 (value h.val ε) :=
    (d.sqrt fun z => (weight_pos p _ z).ne').sqrt fun z => (Real.sqrt_pos.mpr (weight_pos p _ z)).ne'
  exact ⟨r,contDiff_const.div (contDiff_const.mul (r.pow 3))
    (fun z => mul_ne_zero two_ne_zero (pow_ne_zero _ (value_pos p _ z).ne'))⟩

end Ricci5.Kato
