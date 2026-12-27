import Ricci5.KummerEchoInner

/-! # The exact second variation of the area along a period curve -/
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
theorem dot_at (h : HasDerivAt P u₀ t) (q : HasDerivAt Q u₁ t) :
    HasDerivAt (fun s => dot (P s) (Q s)) (dot u₀ (Q t) + dot (P t) u₁) t :=
  hasDerivWithinAt_univ.mp (dot_rate h.hasDerivWithinAt q.hasDerivWithinAt)

omit [FlatShape] in
theorem area_second (h : ∀ s, HasDerivAt P (Q s) s) (q : HasDerivAt Q u₁ t)
    (m : ∀ s, ALE.regular (P s)) (e : ContDiff ℝ 2 P) :
    magnitude (P t) * deriv (deriv (magnitude ∘ P)) t =
      dot (Q t) (Q t) + dot (P t) u₁ - deriv (magnitude ∘ P) t ^ 2 := by
  have d : ContDiff ℝ 2 (magnitude ∘ P) := contDiff_iff_contDiffAt.mpr fun x =>
    (((m x).area.of_le (by simp)).comp x e.contDiffAt)
  have d₁ := (d.differentiable (by norm_num) t).hasDerivAt
  have d₂ : ContDiff ℝ 1 (deriv (magnitude ∘ P)) := (contDiff_succ_iff_deriv.mp d).2.2
  have r := d₁.mul (d₂.differentiable one_ne_zero t).hasDerivAt
  have v : (magnitude ∘ P) * deriv (magnitude ∘ P) = fun s => dot (P s) (Q s) :=
    funext fun s => area_deriv (h s) (m s)
  rw [v] at r
  have a := r.unique (dot_at (h t) q)
  simp only [Function.comp_apply] at a
  linarith

end Ricci5.Echo
