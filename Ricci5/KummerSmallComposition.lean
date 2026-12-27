import Ricci5.KummerCompositeBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Only positive derivatives of the outer function need be small.
Subtract its value at the image of the current parameter before applying
the pointwise composition estimate. -/
open Set
namespace Ricci5.Kummer.RealGeometry

theorem composite_positive_order {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U V : Set ℝ} {f : ℝ → X} {φ : ℝ → ℝ} {C D : ℕ → ℝ} {ε : ℝ}
    (hu : IsOpen U) (hv : IsOpen V) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) (maps : MapsTo φ U V) (he : 0 ≤ ε)
    (bf : ∀ n b, n ≠ 0 → b ∈ V → ‖iteratedDeriv n f b‖ ≤ C n * ε)
    (bp : ∀ n u, u ∈ U → ‖iteratedDeriv n φ u‖ ≤ D n)
    (n : ℕ) (u : ℝ) (hn : n ≠ 0) (hit : u ∈ U) :
    ‖iteratedDeriv n (f ∘ φ) u‖ ≤ compositeCost C D n * ε := by
  let K (F : ℕ → ℝ) := 1 + ∑ i ∈ Finset.range (n+1), |F i|
  have major (F : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) : F i ≤ K F := by
    refine (le_abs_self _).trans ?_
    exact (Finset.single_le_sum (f:=fun j => |F j|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (le_add_of_nonneg_left zero_le_one)
  let g := fun z => f (φ u) - f z
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g V := contDiffOn_const.sub hf
  have outer (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i g V (φ u)‖ ≤ K C * ε := by
    rw [iteratedFDerivWithin_of_isOpen i hv (maps hit), norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    by_cases hi0 : i = 0
    · subst i
      rw [iteratedDeriv_zero]
      simp only [g, sub_self, norm_zero]
      unfold K
      positivity
    · unfold g
      rw [iteratedDeriv_const_sub (Nat.pos_of_ne_zero hi0), iteratedDeriv_neg, norm_neg]
      exact (bf i _ hi0 (maps hit)).trans (mul_le_mul_of_nonneg_right (major C hi) he)
  have inner (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i φ U u‖ ≤ (K D)^i := by
    rw [iteratedFDerivWithin_of_isOpen i hu hit, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have one : 1 ≤ K D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact ((bp i _ hit).trans (major D hi)).trans (le_self_pow₀ one (Nat.ne_of_gt lo))
  have bound := norm_iteratedFDerivWithin_comp_le hg hφ (by simp)
    hv.uniqueDiffOn hu.uniqueDiffOn maps hit outer inner
  rw [iteratedFDerivWithin_of_isOpen n hu hit, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at bound
  have shift : g ∘ φ = fun z => f (φ u) - (f ∘ φ) z := rfl
  rw [shift, iteratedDeriv_const_sub (Nat.pos_of_ne_zero hn), iteratedDeriv_neg, norm_neg] at bound
  exact bound.trans_eq (by rw [← mul_assoc, mul_right_comm]; rfl)

end Ricci5.Kummer.RealGeometry
