import Ricci5.KummerEchoMeasures
import Ricci5.KummerMomentFlowPick

/-! # Weighted readings of a source before its moment is removed -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Capture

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

open Echo (sizeAt label area direction gauge band narrow integral)

def Admits (w : GroupData (L:=L) e p n) :=
  ∀ᶠ i in p, ProductAtlas.Forcing (w.index i).T L.p.α (w.F i)

def body (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i₀ : Tip) (i : ℕ) (y : Y) :=
  CapRead.field patch i₀ (w.F i) (atTime (σ i) (δ i) y) (angle (θ i) (δ i) y)

def raw (w : GroupData (L:=L) e p n) (σ δ θ g : ℕ → ℝ) (z : Y) (i₀ : Tip)
    (d₀ : Bool) (o : ℕ → EulerShell) (i : ℕ) :=
  let a := mass w σ δ θ z
  Averaging.line (sizeAt a o i) (δ i^2 * rent w σ δ θ g (sizeAt a o) z i)
    (σ i) (θ i) (δ i) i₀ d₀ (label a o d₀ i) (w.F i)

variable (l : ∀ᶠ i in p, NearBand (Rescaling.mass w σ δ θ z) o i)
    (u₀ : Tendsto (fun n => Averaging.unit ((Rescaling.mass w σ δ θ z) n) (o n)) p (𝓝 x))
    (v₀ : BoltFrame.den d₀ x ≠ 0)

include m l u₀ v₀
theorem readings (i₀ : Tip) (j : J) :
    Controlled p T L.p.α (fun n => raw w σ δ θ g z i₀ d₀ o n j) z := by
  have k := gauge m
  have f : Tendsto (label (Rescaling.mass w σ δ θ z) o d₀) p (𝓝 (point d₀ x)) :=
    (BoltFrame.smooth_point v₀).continuousAt.tendsto.comp u₀
  have q := m.radial (R:=(sizeAt (Rescaling.mass w σ δ θ z) o)) f
    (Eventually.of_forall fun _ => Averaging.low (k.pos _) _)
    (l.mono fun _ h => h.2) (k.front l u₀ v₀) i₀ d₀ true j
  simp only [Optics.Good,ite_true] at q
  exact q.controlled

theorem vertical (i₁ j₁ : Fin 4) :
    Controlled p T L.p.α (fun n y => CapRead.block (live (raw w σ δ θ g z i₀ d₀ o n) y)
      (direction (Rescaling.mass w σ δ θ z) o d₀ (area w σ δ θ) i₁ n y)
      (direction (Rescaling.mass w σ δ θ z) o d₀ (area w σ δ θ) j₁ n y)) z :=
  Averaging.eval (V:=fun n => live (raw w σ δ θ g z i₀ d₀ o n))
    m.timed.member L.p.holder (readings m l u₀ v₀ i₀)
    ((gauge m).vector u₀ v₀ i₁) ((gauge m).vector u₀ v₀ j₁)

end Ricci5.Capture
