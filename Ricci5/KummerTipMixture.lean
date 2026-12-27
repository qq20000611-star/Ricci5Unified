import Ricci5.KummerTipDirection
import Ricci5.KummerTipSourceSum
import Ricci5.KummerSmallFrechetBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Pulling a sum of source one-forms back by the nonlinear parameter
map. The directional factor also varies with the parameter and hence
one more derivative of the map is needed. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry

def tipSourceCost (D C : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Fintype.card Tip : ℝ) * frechetSmulCost (fun k => D (k+1)) (frechetCompCost D C) n

def tipMixture {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Tip → ℝ → F) (s : (Tip → ℝ) → Tip → ℝ) (h u : Tip → ℝ) : F :=
  ∑ t, fderiv ℝ s u h t • f t (s u t)

set_option maxHeartbeats 1400000 in
theorem tip_mixture_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Tip → ℝ → F} {s : (Tip → ℝ) → Tip → ℝ} {u h : Tip → ℝ}
    {C D : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hh : ‖h‖ ≤ 1)
    (smooth : ∀ t, ContDiffOn ℝ (⊤ : ℕ∞) (f t) (ball (1:ℝ) (1/2)))
    (bound : ∀ t n, ∀ b ∈ ball (1:ℝ) (1/2), ‖iteratedDeriv n (f t) b‖ ≤ C n * a)
    (ds : ContDiffAt ℝ (⊤ : ℕ∞) s u) (bs : ∀ n, ‖iteratedFDeriv ℝ n s u‖ ≤ D n)
    (hits : ∀ t, s u t ∈ ball (1:ℝ) (1/2)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (tipMixture f s h) u ∧
      ∀ n, ‖iteratedFDeriv ℝ n (tipMixture f s h) u‖ ≤ tipSourceCost D C n * a := by
  let L (t : Tip) (v : Tip → ℝ) : F := fderiv ℝ s v h t • f t (s v t)
  let M := frechetSmulCost (fun k => D (k+1)) (frechetCompCost D C)
  have jet (t : Tip) : ContDiffAt ℝ (⊤ : ℕ∞) (L t) u ∧
      ∀ n, ‖iteratedFDeriv ℝ n (L t) u‖ ≤ M n * a := by
    obtain ⟨comp,dir,est⟩ := tip_direction_bounds ds bs hh t
    have df := (smooth t).contDiffAt (isOpen_ball.mem_nhds (hits t))
    have bf (n : ℕ) : ‖iteratedFDeriv ℝ n (f t) (s u t)‖ ≤ C n * a := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact bound t n _ (hits t)
    have d : ContDiffAt ℝ (⊤ : ℕ∞) ((f t) ∘ fun v => s v t) u := df.comp u comp
    have b := small_comp_bound comp df ha (fun n => (est n).1) bf
    exact ⟨dir.smul d,small_smul_bound dir d ha (fun n => (est n).2) b⟩
  exact sum_tip_small (f:=L) (D:=M) (fun t => (jet t).1) (fun t => (jet t).2)

end Ricci5.Kummer.RealGeometry
