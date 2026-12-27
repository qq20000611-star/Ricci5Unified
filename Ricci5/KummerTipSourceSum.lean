import Ricci5.KummerTips
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! At each parameter, summing over tips costs only their cardinality
in the derivative estimates, preserving a common scale factor. -/
namespace Ricci5.Kummer.RealGeometry

theorem sum_tip_small {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Tip → (Tip → ℝ) → F} {u : Tip → ℝ} {D : ℕ → ℝ} {a : ℝ}
    (sm : ∀ t, ContDiffAt ℝ (⊤ : ℕ∞) (f t) u)
    (bd : ∀ t n, ‖iteratedFDeriv ℝ n (f t) u‖ ≤ D n * a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v => ∑ t, f t v) u ∧
    ∀ n, ‖iteratedFDeriv ℝ n (fun v => ∑ t, f t v) u‖ ≤ ((Fintype.card Tip : ℝ) * D n) * a := by
  refine ⟨ContDiffAt.sum (f:=f) (fun t _ => sm t),?_⟩
  intro n
  have hn (t : Tip) (_ : t ∈ Finset.univ) : ContDiffAt ℝ n (f t) u :=
    (sm t).of_le (by simp)
  rw [iteratedFDeriv_fun_sum_apply hn]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t : Tip, D n * a := Finset.sum_le_sum fun t _ => bd t n
    _ = ((Fintype.card Tip : ℝ) * D n) * a := by simp [mul_assoc]

end Ricci5.Kummer.RealGeometry
