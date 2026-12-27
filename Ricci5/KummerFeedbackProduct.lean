import Ricci5.KummerFeedbackArea

/-! # Control of the entire quadratic commutator with a common multiplier -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Feedback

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
open Kummer.Terminal
open Microscope (HasOrder)
variable {D : ℕ → ℝ}

variable (d : Rate w σ δ θ z D)
include m d

variable {I J K Q t₀ s f : ℕ → Field}
theorem combine (i : Controlled p T L.p.α
      (fun n y => 1*g n/(mass w σ δ θ z n)^2*I n y) z)
    (j : Controlled p T L.p.α
      (fun n y => 1*(δ n*g n)/(mass w σ δ θ z n)^2*J n y) z)
    (k : Controlled p T L.p.α
      (fun n y => 1*g n/(mass w σ δ θ z n)^2*K n y) z)
    (q : Controlled p T L.p.α
      (fun n y => mass w σ δ θ z n * g n/(mass w σ δ θ z n)^2*Q n y) z)
    (a : Decays p T L.p.α (fun n y => D n * (δ n^2*t₀ n y)) z)
    (b : Decays p T L.p.α (fun n y => D n * (δ n*s n y)) z)
    (b₀ : Controlled p T L.p.α (fun n y => δ n*s n y) z)
    (u : Decays p T L.p.α (fun n y => D n * (δ n^2*f n y)) z) :
    Decays p T L.p.α (fun n y => D n * g n * ((t₀ n y - f n y + s n y^2)*I n y -
      2*s n y*J n y - s n y^2*K n y + Q n y)) z := by
  have w₁ := Lens.varying ((m.scale.inv₀ m.positive.ne').pow 2) T L.p.α z
  have w₂ := Impulse.scalar_zero d.light T L.p.α z
  have b₂ := b.mul b₀
  have v := (((a.sub u).add b₂).mul i).sub ((b.mul (Controlled.const 2)).mul j)
  apply (((v.sub (b₂.mul k)).mul w₁).add (w₂.mul q)).congr
  filter_upwards [joint_fst.eventually m.timed.pos] with y l
  have a₀ := Rescaling.positive w σ δ θ z y.1
  field_simp

end Ricci5.Feedback
