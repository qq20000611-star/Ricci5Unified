import Ricci5.KummerEchoNormalize

/-! # Small relative area rates in the natural parabolic units -/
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

open Kummer.Terminal
open Microscope (HasOrder)
variable {P Q : ℝ → Spin} {D : Set ℝ} {u₀ u₁ u₂ : Spin} {a : Stage L}

def rate (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ)
    (f : Stage L → ℝ → ℝ → ℝ) (i : ℕ) (y : Y) :=
  f (w.index i) (atTime (σ i) (δ i) y) (angle (θ i) (δ i) y) / area w σ δ θ i y

include m

theorem relative_t :
    Decays p T L.p.α (fun i y => δ i^2 * rate w σ δ θ bt i y) z := by
  apply (first_dot m (s:=.t) (N:=2) (.inr ⟨.inl rfl,rfl⟩)).congr
  filter_upwards [m.timed.maps] with y h
  exact dot_first (band w σ δ θ y.1 y.2).pos
    (time (a:=w.index y.1) h (angle (θ y.1) (δ y.1) y.2)) _

theorem relative_z :
    Decays p T L.p.α (fun i y => δ i * rate w σ δ θ bz i y) z := by
  apply (first_dot m (s:=.z) (N:=1) (.inl ⟨rfl,rfl⟩)).congr
  filter_upwards [m.timed.maps] with y h
  rw [diff,pow_one]
  exact dot_first (band w σ δ θ y.1 y.2).pos
    (space (a:=w.index y.1) h (angle (θ y.1) (δ y.1) y.2)).1 _

theorem relative_zz :
    Decays p T L.p.α (fun i y => δ i^2 * rate w σ δ θ bzz i y) z := by
  have e := diff_decay m (s:=.z) (N:=1) (.inl ⟨rfl,rfl⟩)
  have f := dot_decay (f:=diff w σ δ θ .z 1) (fun j => (e j).controlled) e
  have q := first_dot m (s:=.zz) (N:=2) (.inr ⟨.inr rfl,rfl⟩)
  have k := relative_z m
  apply ((f.add q).sub (k.mul k.controlled)).congr
  filter_upwards [m.timed.maps] with y h
  rw [diff,diff,pow_one,←_root_.sq]
  exact dot_second (band w σ δ θ y.1 y.2).pos
    (space (a:=w.index y.1) h (angle (θ y.1) (δ y.1) y.2)).2 _

end Ricci5.Echo
