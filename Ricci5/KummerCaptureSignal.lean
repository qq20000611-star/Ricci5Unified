import Ricci5.KummerCaptureMean
import Ricci5.KummerEchoSignal

/-! # Smallness of the normalized source moment in the original frame -/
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

def response (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i₀ : Tip) (i : ℕ) (y : Y) :=
  Recenter.measure (area w σ δ θ i y) (material (body w σ δ θ i₀ i y))

def signal (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i₀ : Tip) (i : ℕ) (y : Y) :=
  TestZone.read patch (w.index i).path (w.F i) i₀ (atTime (σ i) (δ i) y)
    (Circle.exp (angle (θ i) (δ i) y))

theorem signal_eq (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (i₀ : Tip) (i : ℕ) (y : Y) :
    signal w σ δ θ i₀ i y =
      Transverse.rotation (spin w σ δ θ i y) (response w σ δ θ i₀ i y) :=
  TestZone.at_exp fits _ _ _ _ _

include m a d
theorem response_decay (i₀ : Tip) (j : Fin 3) :
    Decays p T L.p.α (fun i y => (κ i * g i) * response w σ δ θ i₀ i y j) z := by
  have w₁ := Lens.varying ((m.scale.inv₀ m.positive.ne').pow 2) T L.p.α z
  have h := bound m a i₀ (.first (ALE.testAxis j))
  apply ((Impulse.scalar_zero d T L.p.α z).mul (w₁.mul h)).congr
  filter_upwards [joint_fst.eventually m.timed.pos] with y l
  have k := Rescaling.positive w σ δ θ z y.1
  change (δ y.1 / mass w σ δ θ z y.1)⁻¹ ^ 2 * (1 * (δ y.1^2*g y.1) /
    mass w σ δ θ z y.1 ^ 2 * response w σ δ θ i₀ y.1 y.2 j) * κ y.1 = _
  field_simp

theorem decay (i₀ : Tip) (j : Fin 3) :
    Decays p T L.p.α (fun i y => (κ i*g i) * signal w σ δ θ i₀ i y j) z := by
  obtain ⟨v,k,h⟩ := Echo.track m
  have b := Echo.action (fun i y => Transverse.rotation (period w σ δ θ z i y))
    (fun i y => (κ i*g i) • response w σ δ θ i₀ i y) (response_decay m a d i₀) j
    (fun i => (h.comp (Transverse.rotation_reg (Mark.allowed k) (Spatial.unit i) j)).control)
  apply b.congr
  filter_upwards with y
  have l : Transverse.rotation (period w σ δ θ z y.1 y.2) =
      Transverse.rotation (spin w σ δ θ y.1 y.2) := by
    apply LinearMap.ext
    intro u
    change Recenter.rotate _ u = Recenter.rotate _ u
    rw [Recenter.rotate,Recenter.rotate,period,PeriodFrame.lift_scale _
      (inv_pos.mpr (sq_pos_of_pos (Rescaling.positive _ _ _ _ _ _)))]
  rw [l,map_smul,Pi.smul_apply,smul_eq_mul,signal_eq]

end Ricci5.Capture
