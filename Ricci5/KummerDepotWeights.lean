import Ricci5.KummerDepotFeedback
import Ricci5.KummerMeterComplete

/-! # A common scale for the unnormalized difference and the feedback -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Depot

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

open Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos)
variable {A : Stage L} {F G : Focus A}
    {B : ℕ → Stage L} {H : ∀ i, Focus (B i)} {s : ℝ}

variable (run : Parcel.Run L c p) (H₀ : ∀ i, Focus (run.index i))

def normal (c : ℝ) (F : Focus A) := weight (c+300) F / Strong.allowance A.l

theorem positive (c : ℝ) (F : Focus A) : 0 < normal c F :=
  div_pos (weight_pos _ _) (Strong.paid A.small)

theorem relation (c : ℝ) (F : Focus A) :
    multiplier F * weight c F * (Safety.budget A.l)⁻¹ = normal c F := by
  unfold multiplier normal Strong.allowance
  simp only [weight,Strong.scale F.pos]
  change ((Strong.root A.l * F.size^300)⁻¹) * _ * _ = _
  have := F.pos
  have := Strong.positive A.small
  have := Safety.pos A.small
  field_simp

theorem difference (e₀ : L.p.m = 1000) (u : 1300 ≤ c) (d : c+1 ≤ 2996)
    (h : z ∈ slab 1) (s₀ : ‖z.2‖ ≤ 2) (b₀ : Tip) (j : Fin 3) :
    Decays p 1 L.p.α (fun i y => normal c (H₀ i) *
      TestZone.read patch (run.index i).path (run.change i) b₀
        (atTime (start (H₀ i)) (radius (H₀ i)) y)
        (Circle.exp (angle (H₀ i).u (radius (H₀ i)) y)) j) z := by
  obtain ⟨r,m⟩ := anchor (w:=(Meter.raised run).archive) H₀ h s₀
  apply (Meter.cap run e₀ u d m b₀ j).congr
  filter_upwards with y
  rw [Insert.atChart,Capture.sends,Outside.read_scale,Pi.smul_apply,smul_eq_mul,
    ←mul_assoc,normal,div_eq_mul_inv]
  rfl

end Ricci5.Depot
