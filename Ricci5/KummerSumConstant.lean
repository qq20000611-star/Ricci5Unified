import Ricci5.KummerSumProjection

/-! Uniform bounds after subtracting the common value at all tips
except the distinguished one. The correction contributes only at
order zero, where its norm is bounded by the center readings. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry

theorem sum_constant_bounds {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Tip → ℝ → F} {M : ℕ → ℝ} (t₀ : Tip)
    (sm : ∀ t, ContDiffOn ℝ (⊤ : ℕ∞) (B t) (ball (1:ℝ) (1/2)))
    (bd : ∀ t n b, b ∈ ball (1:ℝ) (1/2) → ‖iteratedDeriv n (B t) b‖ ≤ M n) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Tip → ℝ => (∑ t, B t (u t)) - ((∑ t, B t 1) - B t₀ 1)) (ball 1 (1/2)) ∧
    ∀ n u, u ∈ ball (1:Tip → ℝ) (1/2) →
      ‖iteratedFDeriv ℝ n (fun v : Tip → ℝ =>
        (∑ t, B t (v t)) - ((∑ t, B t 1) - B t₀ 1)) u‖ ≤
        (2 * (Fintype.card Tip : ℝ) + 1) * M n := by
  obtain ⟨smooth,est⟩ := sum_projection_bounds sm bd
  refine ⟨smooth.sub contDiffOn_const,?_⟩
  intro n u hu
  have h₀ := bd t₀ n 1 (mem_ball_self (by norm_num))
  have nonneg : 0 ≤ M n := (norm_nonneg _).trans h₀
  have h := est n u hu
  cases n with
  | zero =>
    have base := est 0 1 (mem_ball_self (by norm_num))
    rw [norm_iteratedFDeriv_zero] at h base ⊢
    rw [iteratedDeriv_zero] at h₀
    exact (norm_sub_le _ _).trans ((add_le_add h ((norm_sub_le _ _).trans
      (add_le_add base h₀))).trans_eq (by ring))
  | succ n =>
    have up : (Fintype.card Tip : ℝ) ≤ 2 * (Fintype.card Tip : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card Tip)]
    simpa only [iteratedFDeriv_succ_eq_comp_right,fderiv_sub_const] using
      h.trans (mul_le_mul_of_nonneg_right up nonneg)

end Ricci5.Kummer.RealGeometry
