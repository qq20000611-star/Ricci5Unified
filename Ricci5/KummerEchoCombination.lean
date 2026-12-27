import Ricci5.KummerEchoRelative

/-! # Combining rescaled integrals with relative rates -/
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

omit [FlatShape] in
theorem algebra (a d g t s f I J K Q : ℝ) (h : 0 < a) (k : 0 < d) :
    (d/a)⁻¹^2 * ((1*g/a^2 * I) * (d^2*t - d^2*f + d*s*(d*s)) -
      (1*(d*g)/a^2 * J)*(2*(d*s)) - (1*g/a^2 * K)*(d*s*(d*s))) +
      (a*g/a^2 * Q)*a = g*((t-f+s^2)*I - 2*s*J - s^2*K + Q) := by
  field_simp

variable {I J K Q t₀ s f : ℕ → Field}
include m
theorem combine (i : Controlled p T L.p.α
      (fun n y => 1*g n/(mass w σ δ θ z n)^2*I n y) z)
    (j : Controlled p T L.p.α
      (fun n y => 1*(δ n*g n)/(mass w σ δ θ z n)^2*J n y) z)
    (k : Controlled p T L.p.α
      (fun n y => 1*g n/(mass w σ δ θ z n)^2*K n y) z)
    (q : Controlled p T L.p.α
      (fun n y => mass w σ δ θ z n * g n/(mass w σ δ θ z n)^2*Q n y) z)
    (a : Decays p T L.p.α (fun n y => δ n^2*t₀ n y) z)
    (b : Decays p T L.p.α (fun n y => δ n*s n y) z)
    (u : Decays p T L.p.α (fun n y => δ n^2*f n y) z) :
    Decays p T L.p.α (fun n y => g n * ((t₀ n y - f n y + s n y^2)*I n y -
      2*s n y*J n y - s n y^2*K n y + Q n y)) z := by
  have w₁ := Lens.varying ((m.scale.inv₀ m.positive.ne').pow 2) T L.p.α z
  have w₂ := Impulse.scalar_zero (collapse w σ δ θ z) T L.p.α z
  have b₂ := b.mul b.controlled
  have v := (((a.sub u).add b₂).mul i).sub ((b.mul (Controlled.const 2)).mul j)
  apply (((v.sub (b₂.mul k)).mul w₁).add (w₂.mul q)).congr
  filter_upwards [joint_fst.eventually m.timed.pos] with y l
  exact algebra _ _ _ _ _ _ _ _ _ _ (Rescaling.positive _ _ _ _ _ _) l

end Ricci5.Echo
