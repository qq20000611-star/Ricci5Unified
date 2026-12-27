import Ricci5.KummerEchoCombination

/-! # Decay of all three raw projection components -/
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

def response (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i₀ : Tip) (i : ℕ) (y : Y) :=
  let a := w.index i
  let t := atTime (σ i) (δ i) y
  let u := angle (θ i) (δ i) y
  Transverse.rawSide (area w σ δ θ i y) (bt a t u) (bz a t u) (bzz a t u)
    (body w σ δ θ i₀ i y) (slope w σ δ θ i₀ i y)

def signal (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i₀ : Tip) (i : ℕ) (y : Y) :=
  CapWrite.shifts (w.index i).path (w.index i).T patch (w.U i) i₀
    (atTime (σ i) (δ i) y) (Circle.exp (angle (θ i) (δ i) y))

theorem signal_eq (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i₀ : Tip) (i : ℕ) (y : Y) :
    signal w σ δ θ i₀ i y =
      -Transverse.rotation (spin w σ δ θ i y) (response w σ δ θ i₀ i y) := by
  simp only [signal,CapWrite.shifts,Pi.neg_apply,CapRead.moment_exp fits,CapRead.atLift]
  rw [Transverse.drift_eq ((w.index i).valid.ready.band _ _)]
  rfl

include m
theorem response_decay (i₀ : Tip) (j : Fin 3) :
    Decays p T L.p.α (fun i y => g i * response w σ δ θ i₀ i y j) z := by
  let v := ALE.testAxis j
  let P := VolumeRead.Profile.first v
  exact combine m (regular_bound m i₀ P.step) (gradient_bound m i₀ P.step)
    (regular_bound m i₀ P.step.step) (shell_bound m i₀ v)
    (relative_t m) (relative_z m) (relative_zz m)

end Ricci5.Echo
