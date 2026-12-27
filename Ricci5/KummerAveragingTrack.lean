import Ricci5.KummerAveragingShape

/-! # Hölder tracking of a moving area and its radial weights -/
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

theorem Gauge.area :
    Track p T α (fun i y => f₀ i y/A i^2) z 1 := Tracking.scalar h.control h.limit

theorem Gauge.opening :
    Track p T α (fun i y => VolumeRead.opening (f₀ i y)/Real.sqrt (A i)) z 1 := by
  have v := (h.area.sqrt one_ne_zero)
  rw [Real.sqrt_one] at v
  have w := v.sqrt one_ne_zero
  rw [Real.sqrt_one] at w
  refine w.congr ?_ rfl
  filter_upwards [h.live] with x t using (opening_scale (h.pos _) t).symm

theorem Gauge.four (o : ℕ → EulerShell) :
    Track p T α (fun i y => (rad (f₀ i y) (o i).1 / radius (A i) (o i))^4) z 1 := by
  obtain ⟨c,_,u⟩ := h.inner o
  have j := Tracking.const u T α z
  have v := (Tracking.fixed 1).add (((h.area.pow 2).sub (Tracking.fixed 1)).mul (j.pow 4))
  refine v.congr ?_ (by ring)
  filter_upwards with x using (rad_power (h.pos _) _ _).symm

theorem Gauge.radial (o : ℕ → EulerShell) :
    Track p T α (fun i y => rad (f₀ i y) (o i).1 / radius (A i) (o i)) z 1 := by
  have v := (h.four o).sqrt one_ne_zero
  rw [Real.sqrt_one] at v
  have w := v.sqrt one_ne_zero
  rw [Real.sqrt_one] at w
  refine w.congr ?_ rfl
  filter_upwards [h.live] with x t
  exact fourth (div_pos (ALE.rad_pos t _) (positive (h.pos _) _))

theorem Gauge.amplitude (o : ℕ → EulerShell) :
    Track p T α (fun i y => (radius (A i) (o i))^4 / A i^2 * amp (f₀ i y) (o i).1) z 1 := by
  apply (h.area.div (h.four o) one_ne_zero).congr _ (div_one 1)
  filter_upwards with y
  rw [amp,div_pow,div_div_eq_mul_div]
  ring

end Ricci5.Averaging
