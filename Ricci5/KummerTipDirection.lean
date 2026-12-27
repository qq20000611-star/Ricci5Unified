import Ricci5.KummerTips
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Projection to a tip has norm at most one. Differentiation along a
fixed direction in the unit ball therefore costs just one extra order
of the original parameter derivative estimate. -/
namespace Ricci5.Kummer.RealGeometry

theorem tip_direction_bounds {f : (Tip → ℝ) → (Tip → ℝ)} {u h : Tip → ℝ} {M : ℕ → ℝ}
    (sm : ContDiffAt ℝ (⊤ : ℕ∞) f u) (bound : ∀ n, ‖iteratedFDeriv ℝ n f u‖ ≤ M n)
    (hh : ‖h‖ ≤ 1) (t : Tip) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v => f v t) u ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v => fderiv ℝ f v h t) u ∧
    ∀ n, ‖iteratedFDeriv ℝ n (fun v => f v t) u‖ ≤ M n ∧
      ‖iteratedFDeriv ℝ n (fun v => fderiv ℝ f v h t) u‖ ≤ M (n+1) := by
  let L := (ContinuousLinearMap.proj t : (Tip → ℝ) →L[ℝ] ℝ)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun w => by
    rw [one_mul]
    exact norm_le_pi_norm w t
  have component {g : (Tip → ℝ) → (Tip → ℝ)} (hg : ContDiffAt ℝ (⊤ : ℕ∞) g u) (n : ℕ) :
      ‖iteratedFDeriv ℝ n (fun v => g v t) u‖ ≤ ‖iteratedFDeriv ℝ n g u‖ :=
    (L.norm_iteratedFDeriv_comp_left (n:=n) hg (by simp)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)
  have df : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) u := sm.fderiv_right (by simp)
  have dir : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => fderiv ℝ f v h) u :=
    df.clm_apply contDiffAt_const
  refine ⟨L.contDiff.contDiffAt.comp u sm, L.contDiff.contDiffAt.comp u dir, fun n =>
    ⟨(component sm n).trans (bound n), (component dir n).trans ?_⟩⟩
  refine (norm_iteratedFDeriv_clm_apply_const df (by simp)).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hh).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact bound (n+1)

end Ricci5.Kummer.RealGeometry
