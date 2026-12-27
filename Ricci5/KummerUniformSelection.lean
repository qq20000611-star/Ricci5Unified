import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-! A common positive scale follows by testing one choice of indices.
At step n it suffices to choose the worst index among n scales. -/
open Filter
namespace Ricci5.Kummer

theorem uniform_of_selection (Q : ℕ → ℕ → ℝ → Prop)
    (anti : ∀ (n j : ℕ) {t s : ℝ}, 0 < t → t ≤ s → Q n j s → Q n j t)
    (sel : ∀ j : ℕ → ℕ, ∃ s : ℝ, 0 < s ∧ ∀ᶠ n in atTop, Q n (j n) s) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ n in atTop, ∀ j, Q n j s := by
  let r (k : ℕ) := 1 / (k + 1 : ℝ)
  have den (k : ℕ) : 0 < (k + 1 : ℝ) := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have pos (k : ℕ) : 0 < r k := one_div_pos.mpr (den k)
  have dec : Antitone r := fun k m h =>
    one_div_le_one_div_of_le (den k) (add_le_add (Nat.cast_le.mpr h) le_rfl)
  -- A failure at the smallest scale is also a failure at every larger scale.
  have worst (n m : ℕ) : ∃ i, ∀ k < m, Q n i (r k) → ∀ j, Q n j (r k) := by
    induction m with
    | zero => exact ⟨0,fun k hk => (Nat.not_lt_zero k hk).elim⟩
    | succ m ih =>
      by_cases ok : ∀ j, Q n j (r m)
      · obtain ⟨i,hi⟩ := ih
        refine ⟨i,fun k hk h => ?_⟩
        rcases (Nat.le_of_lt_succ hk).lt_or_eq with lt|rfl
        · exact hi k lt h
        · exact ok
      · obtain ⟨i,bad⟩ := not_forall.mp ok
        exact ⟨i,fun _ hk h => (bad (anti n i (pos m) (dec (Nat.le_of_lt_succ hk)) h)).elim⟩
  let j (n : ℕ) := (worst n n).choose
  obtain ⟨s,hs,good⟩ := sel j
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hs
  refine ⟨r k,pos k,(good.and (eventually_gt_atTop k)).mono ?_⟩
  intro n hn
  exact (worst n n).choose_spec k hn.2 (anti n (j n) (pos k) hk.le hn.1)

end Ricci5.Kummer
