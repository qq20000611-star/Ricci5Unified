import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Positivity

/-! A scalar change of parameter preserves uniform derivative bounds
with the original small factor. The new constants involve only finite
sums of the bounds through the requested order. -/
noncomputable section
open Set
namespace Ricci5.Kummer.RealGeometry

def compositeCost (C D : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (1 + ∑ i ∈ Finset.range (n+1), |C i|) *
    (1 + ∑ i ∈ Finset.range (n+1), |D i|)^n

theorem compositeCost_pos (C D : ℕ → ℝ) (n : ℕ) : 0 < compositeCost C D n := by
  have hp : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  unfold compositeCost
  positivity

theorem composite_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U V : Set ℝ} {f : ℝ → X} {φ : ℝ → ℝ} {C D : ℕ → ℝ} {ε : ℝ}
    (hu : IsOpen U) (hv : IsOpen V) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) (maps : MapsTo φ U V) (he : 0 ≤ ε)
    (bf : ∀ n b, b ∈ V → ‖iteratedDeriv n f b‖ ≤ C n * ε)
    (bp : ∀ n u, u ∈ U → ‖iteratedDeriv n φ u‖ ≤ D n)
    (n : ℕ) (u : ℝ) (hit : u ∈ U) :
    ‖iteratedDeriv n (f ∘ φ) u‖ ≤ compositeCost C D n * ε := by
  let K (F : ℕ → ℝ) := 1 + ∑ i ∈ Finset.range (n+1), |F i|
  have major (F : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) : F i ≤ K F := by
    refine (le_abs_self _).trans ?_
    exact (Finset.single_le_sum (f:=fun j => |F j|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (le_add_of_nonneg_left zero_le_one)
  have outer (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f V (φ u)‖ ≤ K C * ε := by
    rw [iteratedFDerivWithin_of_isOpen i hv (maps hit), norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (bf i _ (maps hit)).trans (mul_le_mul_of_nonneg_right (major C hi) he)
  have inner (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i φ U u‖ ≤ (K D)^i := by
    rw [iteratedFDerivWithin_of_isOpen i hu hit, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have one : 1 ≤ K D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact ((bp i _ hit).trans (major D hi)).trans (le_self_pow₀ one (Nat.ne_of_gt lo))
  have bound := norm_iteratedFDerivWithin_comp_le hf hφ (by simp)
    hv.uniqueDiffOn hu.uniqueDiffOn maps hit outer inner
  rw [iteratedFDerivWithin_of_isOpen n hu hit, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at bound
  exact bound.trans_eq (by rw [← mul_assoc, mul_right_comm]; rfl)

end Ricci5.Kummer.RealGeometry
