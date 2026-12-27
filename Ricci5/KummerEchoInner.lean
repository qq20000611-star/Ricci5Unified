import Ricci5.KummerEchoDerivatives

/-! # First variation of the period magnitude, including one-sided endpoints -/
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

def dot (u₀ u₁ : Spin) := u₀ 0*u₁ 0+u₀ 1*u₁ 1+u₀ 2*u₁ 2

omit [FlatShape] in
theorem dot_rate (h : HasDerivWithinAt P u₀ D t) (q : HasDerivWithinAt Q u₁ D t) :
    HasDerivWithinAt (fun s => dot (P s) (Q s)) (dot u₀ (Q t) + dot (P t) u₁) D t := by
  have e (i) := (hasDerivWithinAt_pi.mp h i).mul (hasDerivWithinAt_pi.mp q i)
  apply (((e 0).add (e 1)).add (e 2)).congr_deriv
  unfold dot
  ring

omit [FlatShape] in
theorem dot_self (v : Spin) : magnitude v * magnitude v = dot v v := by
  rw [← _root_.sq,PeriodFrame.magnitude_sq,PeriodFrame.horizontal_sq]
  simp [dot,_root_.sq]

omit [FlatShape] in
theorem area_d (h : HasDerivWithinAt P u₀ D t) (m : ALE.regular (P t))
    (k : UniqueDiffWithinAt ℝ D t) :
    magnitude (P t) * derivWithin (magnitude ∘ P) D t = dot (P t) u₀ := by
  have b := ((m.area.differentiableAt (by simp)).comp_differentiableWithinAt t
    h.differentiableWithinAt).hasDerivWithinAt
  have d := (b.mul b)
  have e : ((magnitude ∘ P) * (magnitude ∘ P)) =
      (fun s => dot (P s) (P s)) := funext fun _ => dot_self _
  rw [e] at d
  have j := (d.derivWithin k).symm.trans ((dot_rate h h).derivWithin k)
  simp only [Function.comp_apply,dot] at j ⊢
  linarith

omit [FlatShape] in
theorem area_deriv (h : HasDerivAt P u₀ t) (m : ALE.regular (P t)) :
    magnitude (P t) * deriv (magnitude ∘ P) t = dot (P t) u₀ := by
  simpa only [derivWithin_univ] using area_d (D:=univ) h.hasDerivWithinAt m
    uniqueDiffWithinAt_univ

end Ricci5.Echo
