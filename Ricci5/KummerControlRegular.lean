import Ricci5.KummerDirectionalBounds
import Ricci5.KummerSpatialIncrement
import Ricci5.KummerClassicalJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Recover ordinary spatial differentiability from ordered directional
control on the full second jet. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Spatial
open Schauder Schauder.SecondOrder
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {o : E} {s α A : ℝ} {k : ℕ}

theorem Control.regular {g : E → Y} (h : Control (closedBall o s) α k g A) (ha : 0 < α) :
    ContDiffOn ℝ k g (ball o s) := by
  induction k generalizing g with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rw [Metric.continuousAt_iff']
    intro ε he
    have hc : Continuous (fun y : E => A * dist y x ^ α) :=
      continuous_const.mul ((Real.continuous_rpow_const ha.le).comp (continuous_id.dist continuous_const))
    have less : ∀ᶠ y in 𝓝 x, A * dist y x ^ α < ε :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa [Real.zero_rpow ha.ne'] using he)
    filter_upwards [isOpen_ball.mem_nhds hx,less] with y hy hit
    rw [dist_eq_norm]
    exact (h.base.osc y (ball_subset_closedBall hy) x (ball_subset_closedBall hx)).trans_lt hit
  | succ n ih =>
    exact gain_one isOpen_ball (fun x hx => ((h.diff x (ball_subset_closedBall hx)).differentiableAt
      one_ne_zero).differentiableWithinAt) (fun _ hv => ih (h.step hv))

set_option synthInstance.maxSize 8192
theorem Control.jet_regular {g : E → E} (h : Control (closedBall o s) α k (fullJet g) A)
    (ha : 0 < α) (hg : ∀ x ∈ ball o s, ContDiffAt ℝ 2 g x) :
    ContDiffOn ℝ (k+2 : ℕ) g (ball o s) := by
  have hh := h.regular ha
  have h2 : ContDiffOn ℝ k (fderiv ℝ (fderiv ℝ g)) (ball o s) := hh.snd.snd
  have h1 : ContDiffOn ℝ (k+1 : ℕ) (fderiv ℝ g) (ball o s) := by
    rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun x hx => (((hg x hx).fderiv_right (m:=1) (by norm_num)).differentiableAt
      one_ne_zero).differentiableWithinAt,by simp,h2⟩
  change ContDiffOn ℝ ((k+1)+1 : ℕ) g (ball o s)
  rw [Nat.cast_add _ 1,Nat.cast_one,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  exact ⟨fun x hx => ((hg x hx).differentiableAt (by norm_num)).differentiableWithinAt,by simp,h1⟩

end Ricci5.Kummer.Spatial
