import Ricci5.KummerSmallFrechetBounds
import Ricci5.KummerTips

/-! Positive orders of the normalized metric entry split into a constant
entry times a derivative of the normalization and a product with the
small metric correction. Both contributions retain the same factor. -/
namespace Ricci5.Kummer.RealGeometry

theorem metric_jet_product {c f : (Tip → ℝ) → ℝ} {u : Tip → ℝ}
    {D C H : ℕ → ℝ} {b ε : ℝ}
    (dc : ContDiffAt ℝ (⊤ : ℕ∞) c u) (df : ContDiffAt ℝ (⊤ : ℕ∞) f u)
    (he : 0 ≤ ε) (hb : |b| ≤ 1)
    (bc : ∀ n, ‖iteratedFDeriv ℝ n c u‖ ≤ D n)
    (pc : ∀ n, 0 < n → ‖iteratedFDeriv ℝ n c u‖ ≤ H n * ε)
    (bf : ∀ n, ‖iteratedFDeriv ℝ n f u‖ ≤ C n * ε) (n : ℕ) (hn : 0 < n) :
    ‖iteratedFDeriv ℝ n (fun v => c v * (b + f v)) u‖ ≤
      (H n + frechetSmulCost D C n) * ε := by
  have sm : ContDiffAt ℝ n c u := dc.of_le (by simp)
  have left : ContDiffAt ℝ n (b • c) u := contDiffAt_const.smul sm
  have right : ContDiffAt ℝ n (fun v => c v • f v) u := (dc.smul df).of_le (by simp)
  have decomp : (fun v => c v * (b + f v)) = b • c + (fun v => c v • f v) := by
    funext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_comm b]
  rw [decomp, iteratedFDeriv_add_apply left right, iteratedFDeriv_const_smul_apply sm, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (small_smul_bound dc df he bc bf n))
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (pc n hn)

end Ricci5.Kummer.RealGeometry
