import Ricci5.KummerEchoInner

/-! # Normalized dot products for relative period rates -/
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
theorem dot_scale (a b : ℝ) (u v : Spin) :
    dot (a • u) (b • v) = a*b*dot u v := by
  simp only [dot,Pi.smul_apply,smul_eq_mul]
  ring

omit [FlatShape] in
theorem dot_first {b x : ℝ} (h : 0 < b) (k : b*x = dot v u₀) (d : ℝ) :
    dot (b⁻¹ • v) ((d/b) • u₀) = d * (x/b) := by
  rw [dot_scale,←k]
  field_simp

omit [FlatShape] in
theorem dot_second {b x y : ℝ} (h : 0 < b)
    (k : b*y = dot u₀ u₀ + dot v u₁ - x^2) (d : ℝ) :
    dot ((d/b) • u₀) ((d/b) • u₀) + dot (b⁻¹ • v) ((d^2/b) • u₁) - (d*(x/b))^2 =
      d^2 * (y/b) := by
  rw [dot_scale,dot_scale]
  field_simp
  linarith only [congrArg (fun x => d^2*x) k]

omit [FlatShape] in
theorem dot_decay {f q : ℕ → Y → Spin}
    (k : ∀ j, Controlled p T α (fun i y => f i y j) z)
    (a : ∀ j, Decays p T α (fun i y => q i y j) z) :
    Decays p T α (fun i y => dot (f i y) (q i y)) z :=
  (((a 0).mul (k 0)).add ((a 1).mul (k 1))).add ((a 2).mul (k 2))

end Ricci5.Echo
