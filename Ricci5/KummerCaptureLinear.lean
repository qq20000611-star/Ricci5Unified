import Ricci5.KummerCaptureSignal

/-! # Exact scaling of a source moment without orthogonality -/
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

open Echo (spin period)
variable (a : Admits w) {κ : ℕ → ℝ} (d : Tendsto κ p (𝓝 0))

theorem read (A : Panel.Stage L) (U : Tensor) (l : ℝ) (b₀ : Tip) (t : ℝ) (u : Circle) :
    TestZone.read patch A.path (l • U) b₀ t u = l • TestZone.read patch A.path U b₀ t u :=
  Outside.read_scale _ _ _ _ _ _ _

def sends (w : GroupData (L:=L) e p n) (V : ℕ → Tensor) (i : ℕ) :=
  TestZone.read patch (w.index i).path (V i)

include m a d
theorem normalized {V : ℕ → Tensor} (h : ∀ᶠ i in p, V i = κ i • w.F i) (i₀ : Tip) (j : Fin 3) :
    Decays p T L.p.α (fun i y => g i * sends w V i i₀ (atTime (σ i) (δ i) y)
      (Circle.exp (angle (θ i) (δ i) y)) j) z := by
  apply (decay m a d i₀ j).congr
  filter_upwards [joint_fst.eventually h] with y h₀
  rw [sends,h₀,read,Pi.smul_apply,smul_eq_mul,signal]
  ring

end Ricci5.Capture
