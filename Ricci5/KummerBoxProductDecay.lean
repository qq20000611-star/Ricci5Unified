import Ricci5.KummerBoxProductJets

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! For a positive order derivative every Leibniz summand contains
at least one decaying factor, even when neither undifferentiated factor
has a small bound. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder

private theorem decay_term {ε a b : ℝ} {i j : ℕ}
    (he : 0 ≤ ε) (le : ε ≤ 1) (nz : i ≠ 0 ∨ j ≠ 0)
    (ha : 0 ≤ a * (if i = 0 then 1 else ε))
    (hb : 0 ≤ b * (if j = 0 then 1 else ε)) :
    a * (if i = 0 then 1 else ε) * (b * (if j = 0 then 1 else ε)) ≤ a * (b * ε) := by
  by_cases hi : i = 0
  · simp [hi,nz.resolve_left (not_not.mpr hi)]
  by_cases hj : j = 0
  · simp only [ite_eq_right hi,ite_eq_left hj,mul_one]
    exact (mul_right_comm _ _ _).trans (mul_assoc _ _ _) |>.le
  rw [ite_eq_right hi] at ha ⊢
  rw [ite_eq_right hj] at hb ⊢
  rcases he.eq_or_lt with hz | hp
  · simp [← hz]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (nonneg_of_mul_nonneg_left ha hp) le) hb

theorem box_product_decay {U : Set E} {s α ε u : ℝ} {f g : ℝ → E → ℝ} {M C : ℕ → ℝ}
    (hs : 0 ≤ s) (he : 0 ≤ ε) (le : ε ≤ 1)
    (hf : ∀ x ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) (fun t => f t x) u)
    (hg : ∀ x ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) (fun t => g t x) u)
    (bf : ∀ n, Box U s α (fun x => iteratedDeriv n (fun t => f t x) u)
      (M n * (if n = 0 then 1 else ε)))
    (bg : ∀ n, Box U s α (fun x => iteratedDeriv n (fun t => g t x) u)
      (C n * (if n = 0 then 1 else ε)))
    (n : ℕ) (hn : n ≠ 0) :
    Box U s α (fun x => iteratedDeriv n (fun t => f t x * g t x) u)
      (2 * scalarProductCost M C n * ε) := by
  apply (box_product_jet (ε := 1) (M := fun i => M i * (if i = 0 then 1 else ε))
    (C := fun i => C i * (if i = 0 then 1 else ε)) hs hf hg bf
    (fun i => by rw [mul_one]; exact bg i) n).mono
  rw [mul_one,mul_assoc 2 _ ε]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [scalarProductCost,scalarProductCost,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mul_assoc (n.choose i : ℝ),mul_assoc (M i) (C (n-i)) ε]
  exact mul_le_mul_of_nonneg_left
    (decay_term he le (by omega : i ≠ 0 ∨ n-i ≠ 0) (bf i).nonneg (bg (n-i)).nonneg)
    (Nat.cast_nonneg _)

end Ricci5.Kummer.RealGeometry
