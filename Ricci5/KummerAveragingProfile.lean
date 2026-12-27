import Ricci5.KummerAveragingTrack

/-! # Uniform coefficients for every logarithmic derivative of the test profile -/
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

variable (h : Gauge p T α A f₀ z)
include h

theorem Gauge.damp (j : Tendsto (micro A o) p (𝓝 c)) :
    Track p T α (fun i y => VolumeRead.damp (f₀ i y) (o i).1) z (c^4) := by
  have v := ((h.area.mul (h.amplitude o)).mul ((Tracking.const j T α z).pow 4))
  refine v.congr ?_ (by ring)
  filter_upwards with y
  rw [VolumeRead.damp,micro]
  have a := h.pos y.1
  have r := positive a (o y.1)
  field_simp

theorem Gauge.relative (j : Tendsto (macroScale A o) p (𝓝 c)) :
    Track p T α (fun i y => rad (f₀ i y) (o i).1 / Real.sqrt (A i)) z c := by
  have v := (h.radial o).mul (Tracking.const j T α z)
  refine v.congr ?_ (one_mul c)
  filter_upwards with y
  rw [macroScale,←mul_div_assoc,div_mul_cancel₀ _ (positive (h.pos _) _).ne']

theorem Gauge.arguments (u : Tendsto (micro A o) p (𝓝 l₀))
    (j : Tendsto (macroScale A o) p (𝓝 c)) :
    Track p T α (fun i y => VolumeRead.args (f₀ i y) (o i).1) z (2*c,l₀^4) := by
  have a := ((Tracking.fixed 2).mul (h.relative j)).div h.opening one_ne_zero
  apply (a.prod (h.damp u)).congr _ (by simp)
  filter_upwards [h.live] with y e
  have r := Real.sqrt_pos.mpr (h.pos y.1)
  rw [VolumeRead.args,←mul_div_assoc,div_div_div_cancel_right₀ r.ne']

theorem Gauge.profile (L : Profile) :
    Coefficients p T α A f₀ (Transverse.profile L) (fun _ => 1) z := by
  intro o d i j
  obtain ⟨c,_,u⟩ := h.inner o
  obtain ⟨s,_,v⟩ := h.outer d
  have q := (h.arguments u v).comp ((L.smooth i j).contDiffAt.of_le (by simp))
  apply ((h.amplitude o).mul q).control.congr
  filter_upwards with y
  simp only [Transverse.profile,mul_one,mul_assoc]

end Ricci5.Averaging
