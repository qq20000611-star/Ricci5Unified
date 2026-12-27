import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Multiplication by a smooth scalar family preserves a common scale
factor in the bounds for every parameter derivative. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry

def scalarProductCost (D C : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * D i * C (n-i)

theorem scalarProductCost_nonneg {D C : ℕ → ℝ}
    (hD : ∀ k, 0 ≤ D k) (hC : ∀ k, 0 ≤ C k) (n : ℕ) :
    0 ≤ scalarProductCost D C n := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD i)) (hC _)

theorem scalar_product_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set ℝ} {a : ℝ → ℝ} {u : ℝ → X} {D C : ℕ → ℝ} {ε : ℝ}
    (hu : IsOpen U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (ba : ∀ n b, b ∈ U → ‖iteratedDeriv n a b‖ ≤ D n)
    (bf : ∀ n b, b ∈ U → ‖iteratedDeriv n u b‖ ≤ C n * ε)
    (n : ℕ) (b : ℝ) (hit : b ∈ U) :
    ‖iteratedDeriv n (fun t => a t • u t) b‖ ≤ scalarProductCost D C n * ε := by
  have h := norm_iteratedFDerivWithin_smul_le (n:=n) ha hf hu.uniqueDiffOn hit (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hu hit,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  rw [scalarProductCost, Finset.sum_mul]
  refine h.trans (Finset.sum_le_sum ?_)
  intro i _
  rw [mul_assoc _ (C (n-i)) ε]
  have di := (norm_nonneg _).trans (ba i b hit)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ba i b hit) (Nat.cast_nonneg _))
    (bf _ b hit) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) di)

end Ricci5.Kummer.RealGeometry
