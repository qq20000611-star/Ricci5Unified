import Ricci5.KummerEchoEntries

/-! # Uniform local bounds for the rescaled logarithmic and leakage integrals -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Echo

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

open EguchiHanson EguchiHanson.PeriodForm EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet hiding Field
open Averaging (NearBand Entries)
open BoltFrame (material point vector)
variable {o : ℕ → EulerShell} {x : Space4} {i₁ j₁ : Fin 4}

def integral (K : Transverse.Kernel) (f : ℕ → Field)
    (H : ℕ → Y → Bool → C2 → Residual.Form C2) (i : ℕ) (y : Y) :=
  K.read (f i y) (material (H i y))

include m
theorem value_bound (i₀ : Tip) (K : Transverse.Kernel) (d : ℕ → ℝ)
    (l : Averaging.Coefficients p T L.p.α (Rescaling.mass w σ δ θ z) (area w σ δ θ) K d z) :
    Controlled p T L.p.α (fun i y => d i * g i / ((Rescaling.mass w σ δ θ z) i)^2 *
      integral K (area w σ δ θ) (body w σ δ θ i₀) i y) z := by
  apply (gauge m).mean l (values m i₀)
  filter_upwards [m.timed.maps] with v h
  exact (inputs w i₀ h θ).1.int (band _ _ _ _ _ _).pos (narrow _ _ _ _ _ _) _

theorem gradient_bound (i₀ : Tip) (L₀ : VolumeRead.Profile) :
    Controlled p T L.p.α (fun i y => 1 * (δ i * g i) / ((Rescaling.mass w σ δ θ z) i)^2 *
      integral (Transverse.profile L₀) (area w σ δ θ) (slope w σ δ θ i₀) i y) z := by
  apply (gauge m).mean ((gauge m).profile L₀) (gradients m i₀)
  filter_upwards [m.timed.maps] with v h
  exact (inputs w i₀ h θ).2.int (band _ _ _ _ _ _).pos (narrow _ _ _ _ _ _) _

theorem regular_bound (i₀ : Tip) (L₀ : VolumeRead.Profile) :
    Controlled p T L.p.α (fun i y => 1 * g i / ((Rescaling.mass w σ δ θ z) i)^2 *
      integral (Transverse.profile L₀) (area w σ δ θ) (body w σ δ θ i₀) i y) z :=
  value_bound m i₀ _ _ ((gauge m).profile L₀)

theorem shell_bound (i₀ : Tip) (v : Spin) :
    Controlled p T L.p.α (fun i y => (Rescaling.mass w σ δ θ z) i * g i / ((Rescaling.mass w σ δ θ z) i)^2 *
      integral (Transverse.leak v) (area w σ δ θ) (body w σ δ θ i₀) i y) z :=
  value_bound m i₀ _ _ ((gauge m).leak v)

end Ricci5.Echo
