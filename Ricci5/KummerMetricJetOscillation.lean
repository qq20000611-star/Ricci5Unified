import Ricci5.KummerSmallFrechetBounds
import Ricci5.KummerTips

/-! Subtracting the normalized metric entries at two chart points
cancels their common constant part before differentiation. This keeps
the spatial oscillation factor at every parameter order. -/
namespace Ricci5.Kummer.RealGeometry

theorem metric_jet_oscillation {c f g : (Tip → ℝ) → ℝ} {u : Tip → ℝ}
    {D C : ℕ → ℝ} {b ε : ℝ}
    (dc : ContDiffAt ℝ (⊤ : ℕ∞) c u) (df : ContDiffAt ℝ (⊤ : ℕ∞) f u)
    (dg : ContDiffAt ℝ (⊤ : ℕ∞) g u) (he : 0 ≤ ε)
    (bc : ∀ n, ‖iteratedFDeriv ℝ n c u‖ ≤ D n)
    (bf : ∀ n, ‖iteratedFDeriv ℝ n (fun v => f v - g v) u‖ ≤ C n * ε) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun v => c v * (b + f v)) u -
      iteratedFDeriv ℝ n (fun v => c v * (b + g v)) u‖ ≤ frechetSmulCost D C n * ε := by
  have left : ContDiffAt ℝ n (fun v => c v * (b + f v)) u :=
    (dc.mul ((contDiffAt_const (c:=b)).add df)).of_le (by simp)
  have right : ContDiffAt ℝ n (fun v => c v * (b + g v)) u :=
    (dc.mul ((contDiffAt_const (c:=b)).add dg)).of_le (by simp)
  have eq : (fun v => c v * (b + f v)) - (fun v => c v * (b + g v)) =
      fun v => c v • (f v - g v) := by
    funext v
    rw [Pi.sub_apply, ← mul_sub, add_sub_add_left_eq_sub, smul_eq_mul]
  rw [← iteratedFDeriv_sub_apply left right, eq]
  exact small_smul_bound dc (df.sub dg) he bc bf n

end Ricci5.Kummer.RealGeometry
