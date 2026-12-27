import Ricci5.KummerEchoInputs

/-! # Uniform value and axial derivative estimates on unit shell labels -/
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


variable (l : ∀ᶠ i in p, NearBand (Rescaling.mass w σ δ θ z) o i)
    (u₀ : Tendsto (fun n => Averaging.unit ((Rescaling.mass w σ δ θ z) n) (o n)) p (𝓝 x))
    (v₀ : BoltFrame.den d₀ x ≠ 0)

include m l u₀ v₀
theorem raw_jet (i₀ : Tip) (j : J) :
    JetBound p T L.p.α (fun n => Echo.raw w σ δ θ g z i₀ d₀ o n j) z := by
  have k := gauge m
  have f : Tendsto (label (Rescaling.mass w σ δ θ z) o d₀) p (𝓝 (point d₀ x)) :=
    (BoltFrame.smooth_point v₀).continuousAt.tendsto.comp u₀
  have q := m.radial (R:=(sizeAt (Rescaling.mass w σ δ θ z) o)) f
    (Eventually.of_forall fun _ => Averaging.low (k.pos _) _)
    (l.mono fun _ h => h.2) (k.front l u₀ v₀) i₀ d₀ false j
  apply JetBound.congr q
  filter_upwards with y
  rw [Rescaling.field,Optics.factor]
  simp only [Bool.false_eq_true,ite_false,one_mul]
  rfl

theorem vertical (i₁ j₁ : Fin 4) :
    Controlled p T L.p.α (fun n y => CapRead.block (live ((Echo.raw w σ δ θ g z i₀ d₀ o) n) y) ((Echo.direction (Rescaling.mass w σ δ θ z) o d₀ (area w σ δ θ)) i₁ n y) ((Echo.direction (Rescaling.mass w σ δ θ z) o d₀ (area w σ δ θ)) j₁ n y)) z ∧
    Controlled p T L.p.α (fun n y => CapRead.block (Averaging.axis ((Echo.raw w σ δ θ g z i₀ d₀ o) n) y)
      ((Echo.direction (Rescaling.mass w σ δ θ z) o d₀ (area w σ δ θ)) i₁ n y) ((Echo.direction (Rescaling.mass w σ δ θ z) o d₀ (area w σ δ θ)) j₁ n y)) z :=
  Averaging.both (G:=(Echo.raw w σ δ θ g z i₀ d₀ o)) m.timed.member L.p.holder (raw_jet m l u₀ v₀ i₀)
    ((gauge m).vector u₀ v₀ i₁) ((gauge m).vector u₀ v₀ j₁)

theorem raw_smooth (i₀ : Tip) :
    ∀ᶠ y in joint p T z, ∀ j, Smooth T (raw w σ δ θ g z i₀ d₀ o y.1 j) y.2 :=
  eventually_all.mpr fun j => (raw_jet m l u₀ v₀ i₀ j).smooth

end Ricci5.Echo
