import Ricci5.KummerAveragingFlux

/-! # Uniform flux estimates even when the normalized shell collapses -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Averaging

open MeasureTheory Kummer.AxisHeat AtlasHeat Parametrix Cylinder Upgrade
open Metric
variable {I : Type*} {l : Filter I} {p : Ultrafilter ℕ}
    {T α t r M : ℝ} {z y : Y} {f g : I → Field} {D : Set Y}

open EguchiHanson EguchiHanson.PeriodForm EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet hiding Field
open VolumeRead (price)
open ALE (rad amp Spin)
variable {a b w s : ℝ} {q : EulerShell} {A B R g₀ : ℕ → ℝ}
    {o : ℕ → EulerShell} {K : Transverse.Kernel}

variable {f₀ : ℕ → Field} {Q : ℕ → Y → Space4 → Mat4} {g d : ℕ → ℝ}

open Tracking (Track)
open VolumeRead (opening Profile)
variable {c l₀ : ℝ}

open EguchiHanson.AngularForms.RadialTest Kummer.Radial
open ExactCut (flux)
variable {R₀ : ℝ}

theorem flux_smooth (h : 0 ≤ r) :
    ContDiffAt ℝ 1 (fun x : ℝ × ℝ × ℝ => flux x.1 x.2.1 x.2.2) (0,1,r) := by
  have u : ContDiffAt ℝ 1 (fun x : ℝ × ℝ × ℝ => x.2.1) (0,1,r) := by fun_prop
  rcases h.eq_or_lt with e|v
  · subst r
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    have g : ContinuousAt (fun x : ℝ × ℝ × ℝ => x.2.2) (0,1,0) := by fun_prop
    filter_upwards [u.continuousAt.eventually (lt_mem_nhds
      (show (0:ℝ) < 1 by norm_num)),g.eventually_lt (u.continuousAt.div_const 2)
      (show (0:ℝ) < 1/2 by norm_num)] with x p k
    exact ExactCut.flux_off p (fun j => k.not_ge j.1)
  exact (((error_smooth u one_pos v).div_const _).add (contDiffAt_const.mul
    (error_smooth (contDiffAt_const.mul u) (by norm_num) v))).add
    (contDiffAt_const.mul (error_smooth (contDiffAt_const.mul u) (by norm_num) v))

variable (h : Gauge p T α A f₀ z)
include h

theorem Gauge.shrink : Track p T α
    (fun i y => Real.sqrt (f₀ i y)/Real.sqrt (A i)) z 0 := by
  have t := h.small.sqrt
  rw [Real.sqrt_zero] at t
  have f := (h.area.sqrt one_ne_zero).mul (Tracking.const t T α z)
  apply f.congr _ (mul_zero _)
  filter_upwards [h.live] with y l
  have s := h.pos y.1
  rw [Real.sqrt_div l.le,Real.sqrt_sq s.le,div_mul_eq_mul_div]
  have k := Real.sqrt_pos.mpr s
  field_simp
  rw [Real.sq_sqrt s.le]

theorem Gauge.leak (v : Spin) : Coefficients p T α A f₀ (Transverse.leak v) A z := by
  intro o d i j
  obtain ⟨s,k,u⟩ := h.outer d
  have a := (h.shrink.prod (h.opening.prod (h.relative u))).comp (flux_smooth k.1)
  apply ((a.mul (h.amplitude o)).mul (Tracking.fixed (modeMatrix v i j))).control.congr
  filter_upwards with y
  rw [flux_scale (h.pos y.1)]
  simp only [Transverse.leak]
  ring

end Ricci5.Averaging
