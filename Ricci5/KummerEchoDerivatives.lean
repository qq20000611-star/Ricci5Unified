import Ricci5.KummerMicroscopeFactors

/-! # Vanishing jets of the rescaled physical period -/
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

open Kummer.Terminal
open Microscope (HasOrder)
def phaseJet (a : Stage L) (t u : ℝ) (s : Slot) (j : Fin 3) :=
  L.field a.l a.H j s (L.b+t,u)
def jet (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (s : Slot) (i : ℕ) (y : Y) :=
  phaseJet (w.index i) (atTime (σ i) (δ i) y) (angle (θ i) (δ i) y) s

include m
theorem differentiated {s : Slot} {N : ℕ} (d : HasOrder s N) (j : Fin 3) :
    Decays p T L.p.α (fun i y => δ i^N/((Rescaling.mass w σ δ θ z) i)^2 * jet w σ δ θ s i y j) z := by
  have e := grid m
  have b := Tracking.translate (z:=z) (e.differentiated d j)
  have h := e.slow.pow N
  rw [zero_pow (by have := d.degree; omega : N ≠ 0)] at h
  apply ((Impulse.scalar_zero h T L.p.α z).mul b).congr
  filter_upwards [joint_fst.eventually (size m)] with y v
  have l := (anchor w σ δ θ z y.1).long
  rw [Microscope.sampleSlot,Microscope.atPin]
  change _ * L.field _ _ j s (L.b+atTime _ _ y.2,
    angle (angle (θ y.1) (δ y.1) z) (δ y.1) (Tracking.reset z y.2)) * _ = _
  rw [center,Focus.charge,v,jet,phaseJet,div_pow]
  field_simp

end Ricci5.Echo
