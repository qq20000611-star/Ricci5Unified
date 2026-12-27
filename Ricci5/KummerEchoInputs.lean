import Ricci5.KummerEchoGauge

/-! # The physical observations and their two vertical fields -/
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

def body (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i₀ : Tip) (i : ℕ) (y : Y) :=
  CapRead.field patch i₀ (w.U i) (atTime (σ i) (δ i) y) (angle (θ i) (δ i) y)

def slope (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i₀ : Tip) (i : ℕ) (y : Y) :=
  CapRead.slope (CapRead.field patch i₀ (w.U i)) (atTime (σ i) (δ i) y) (angle (θ i) (δ i) y)

theorem eligible (w : GroupData (L:=L) e p n) (i : ℕ) :
    CapRead.Good (w.index i).T (w.U i) := CapRead.good (w.regular i) L.p.holder

theorem inputs (w : GroupData (L:=L) e p n) (i₀ : Tip)
    (b : atTime (σ i) (δ i) y ∈ Icc 0 (w.index i).T) (θ : ℕ → ℝ) :
    Transverse.Eligible (body w σ δ θ i₀ i y) ∧ Transverse.Eligible (slope w σ δ θ i₀ i y) :=
  ⟨(eligible w i).body fits b i₀ _,(eligible w i).axial fits b i₀ _⟩

def sizeAt (A : ℕ → ℝ) (o : ℕ → EulerShell) (i : ℕ) := Averaging.radius (A i) (o i)
def label (A : ℕ → ℝ) (o : ℕ → EulerShell) (d₀ : Bool) (i : ℕ) :=
  point d₀ (Averaging.unit (A i) (o i))

def raw (w : GroupData (L:=L) e p n) (σ δ θ g : ℕ → ℝ) (z : Y) (i₀ : Tip)
    (d₀ : Bool) (o : ℕ → EulerShell) (i : ℕ) :=
  let a := mass w σ δ θ z
  Averaging.line (sizeAt a o i) (rent w σ δ θ g (sizeAt a o) z i)
    (σ i) (θ i) (δ i) i₀ d₀ (label a o d₀ i) (w.U i)

def direction (A : ℕ → ℝ) (o : ℕ → EulerShell) (d₀ : Bool) (B : ℕ → Field)
    (j : Fin 4) (i : ℕ) (y : Y) :=
  vector d₀ (ALE.rad (B i y) (o i).1 / sizeAt A o i) (Averaging.unit (A i) (o i)) (Spatial.unit j)

end Ricci5.Echo
