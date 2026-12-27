import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Uniform bounds for all parameter derivatives of a solution of a linear
equation. Freezing the operator at the point of differentiation cancels
the highest derivative term in the Leibniz estimate. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry

/-- Scalar recursion independent of the spaces and the parameter domain. -/
def iteratedSolveCost (B : ℝ) (M C : ℕ → ℝ) (n : ℕ) : ℝ :=
  |B| * (C n + ∑ i : Fin n,
    (n.choose (i.val+1) : ℝ) * |M (i.val+1)| * iteratedSolveCost B M C (n - (i.val+1)))
termination_by n
decreasing_by
  omega

theorem iteratedSolveCost_nonneg {B : ℝ} {M C : ℕ → ℝ}
    (hC : ∀ n, 0 ≤ C n) (n : ℕ) : 0 ≤ iteratedSolveCost B M C n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [iteratedSolveCost]
    refine mul_nonneg (abs_nonneg _) (add_nonneg (hC n) (Finset.sum_nonneg ?_))
    intro i _
    exact mul_nonneg (by positivity) (ih _ (by omega))

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {U : Set ℝ} {A : ℝ → X →L[ℝ] Y} {w : ℝ → X} {f : ℝ → Y}

theorem frozen_leibniz (hU : IsOpen U) (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U) (n : ℕ) (b : ℝ) (hb : b ∈ U) :
    ‖iteratedDeriv n (fun z => (A b - A z) (w z)) b‖ ≤
      ∑ i : Fin n, (n.choose (i.val+1) : ℝ) *
        ‖iteratedDeriv (i.val+1) A b‖ * ‖iteratedDeriv (n - (i.val+1)) w b‖ := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (n.choose (i+1) : ℝ) *
    ‖iteratedDeriv (i+1) A b‖ * ‖iteratedDeriv (n - (i+1)) w b‖)]
  have hD : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A b - A z) U :=
    contDiffOn_const.sub hA
  have h := norm_iteratedFDerivWithin_clm_apply (n:=n) hD hw
    hU.uniqueDiffOn hb (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hb, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  rw [Finset.sum_range_succ'] at h
  simpa only [iteratedDeriv_zero, sub_self, norm_zero, mul_zero, zero_mul, add_zero,
    iteratedDeriv_const_sub (Nat.succ_pos _), iteratedDeriv_neg, norm_neg] using h

/-- Bounds for the solution jets using only an inverse estimate at each
point. Surjectivity, completeness and compactness are not needed. -/
theorem iterated_solve_bound {B ε : ℝ} {M C : ℕ → ℝ}
    (hU : IsOpen U) (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (eqn : ∀ b ∈ U, A b (w b) = f b)
    (hM : ∀ n b, b ∈ U → ‖iteratedDeriv n A b‖ ≤ M n)
    (hC : ∀ n b, b ∈ U → ‖iteratedDeriv n f b‖ ≤ C n * ε)
    (inv : ∀ b ∈ U, ∀ x, ‖x‖ ≤ B * ‖A b x‖)
    (n : ℕ) (b : ℝ) (hb : b ∈ U) :
    ‖iteratedDeriv n w b‖ ≤ iteratedSolveCost B M C n * ε := by
  let R : ℝ → Y := fun z => (A b - A z) (w z)
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) R U :=
    (contDiffOn_const.sub hA).clm_apply hw
  have freeze : Set.EqOn (A b ∘ w) (f + R) U := by
    intro z hz
    simp only [Function.comp_apply, Pi.add_apply, R, sub_apply, ← eqn z hz]
    abel
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have jet : A b (iteratedDeriv n w b) =
        iteratedDeriv n f b + iteratedDeriv n R b := by
      have h := freeze.iteratedDeriv_of_isOpen hU n hb
      have hn : (n : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by simp
      have nb := hU.mem_nhds hb
      rw [iteratedDeriv_add ((hf.contDiffAt nb).of_le hn) ((hR.contDiffAt nb).of_le hn),
        iteratedDeriv_eq_iteratedFDeriv, (A b).iteratedFDeriv_comp_left (hw.contDiffAt nb) hn] at h
      exact h
    rw [iteratedSolveCost, mul_assoc, add_mul, Finset.sum_mul]
    refine (inv b hb _).trans (mul_le_mul (le_abs_self _) ?_ (norm_nonneg _) (abs_nonneg _))
    rw [jet]
    refine (norm_add_le _ _).trans (add_le_add (hC n b hb) ?_)
    refine (frozen_leibniz hU hA hw n b hb).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [mul_assoc _ (iteratedSolveCost _ _ _ _) ε]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hM _ _ hb).trans (le_abs_self _))
        (by positivity)) (ih _ (by omega))
      (norm_nonneg _) (by positivity)

end Ricci5.Kummer.RealGeometry
