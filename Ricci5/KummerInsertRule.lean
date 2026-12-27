import Ricci5.KummerEchoLimits

/-! # A common insertion criterion for moments of arbitrary data -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Insert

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

open Echo
variable {K : ℕ → Tip → BaseMetric.Path}

def atChart (K : ℕ → Tip → BaseMetric.Path) (σ δ θ : ℕ → ℝ) (i₀ : Tip) (i : ℕ) (y : Y) :=
  K i i₀ (atTime (σ i) (δ i) y) (Circle.exp (angle (θ i) (δ i) y))

def put (w : GroupData (L:=L) e p n) (K : ℕ → Tip → BaseMetric.Path) (i : ℕ) :=
  CapWrite.send fits (w.index i).path (K i)

def Small (w : GroupData (L:=L) e p n) (K : ℕ → Tip → BaseMetric.Path) :=
  ∀ ⦃T σ δ θ g z r⦄, Anchor w T σ δ θ g z r → ∀ i₀ j,
    Decays p T L.p.α (fun i y => g i * atChart K σ δ θ i₀ i y j) z

end Ricci5.Insert
