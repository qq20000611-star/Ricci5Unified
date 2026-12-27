import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! The polynomial with terminal value `X^n` at signed time zero.
At signed time `-1` this is the Hermite normalization in Appendix A4. -/

noncomputable section
open Polynomial Set
namespace Ricci5

def heatPoly (t : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X * heatPoly t n + C (2 * t) * derivative (heatPoly t n)

@[simp] theorem heatPoly_zero (t : ℝ) : heatPoly t 0 = 1 := rfl

theorem heatPoly_succ (t : ℝ) (n : ℕ) :
    heatPoly t (n+1) = X * heatPoly t n + C (2*t) * derivative (heatPoly t n) := rfl

theorem heatPoly_initial (n : ℕ) : heatPoly 0 n = X ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [heatPoly_succ, ih]; simp [pow_succ, mul_comm]

theorem derivative_heatPoly (t : ℝ) (n : ℕ) :
    derivative (heatPoly t (n+1)) = ((n : ℝ[X]) + 1) * heatPoly t n := by
  induction n with
  | zero => simp [heatPoly_succ]
  | succ n ih =>
    calc
      derivative (heatPoly t (n+1+1)) =
          heatPoly t (n+1) + X * derivative (heatPoly t (n+1)) +
            C (2*t) * derivative (derivative (heatPoly t (n+1))) := by
              rw [heatPoly_succ t (n+1)]
              simp [derivative_mul]
      _ = heatPoly t (n+1) + ((n : ℝ[X])+1) *
            (X * heatPoly t n + C (2*t) * derivative (heatPoly t n)) := by
              rw [ih]
              simp [derivative_mul]
              ring
      _ = (((n+1 : ℕ) : ℝ[X]) + 1) * heatPoly t (n+1) := by
              rw [← heatPoly_succ]; push_cast; ring

theorem heatPoly_two_step (t x : ℝ) (n : ℕ) :
    (heatPoly t (n+2)).eval x =
      x * (heatPoly t (n+1)).eval x + 2*t*((n:ℝ)+1)*(heatPoly t n).eval x := by
  rw [heatPoly_succ t (n+1), derivative_heatPoly]
  simp
  ring

/-- Adjacent heat polynomials have no common real root at nonzero signed time. -/
theorem no_common_heat_root {t : ℝ} (ht : t ≠ 0) (n : ℕ) (x : ℝ) :
    ¬ ((heatPoly t n).eval x = 0 ∧ (heatPoly t (n+1)).eval x = 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rintro ⟨hfirst, hnext⟩
    rw [heatPoly_two_step, hfirst, mul_zero, zero_add] at hnext
    have hc : 2 * t * ((n:ℝ)+1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) ht) (by positivity)
    exact ih ⟨(mul_eq_zero.mp hnext).resolve_left hc, hfirst⟩

theorem heat_root_simple {t : ℝ} (ht : t ≠ 0) (n : ℕ) {x : ℝ}
    (hx : (heatPoly t (n+1)).eval x = 0) :
    (derivative (heatPoly t (n+1))).eval x ≠ 0 := by
  rw [derivative_heatPoly]
  simp only [eval_mul, eval_add, eval_natCast, eval_one]
  exact mul_ne_zero (by positivity) (fun h => no_common_heat_root ht n x ⟨h, hx⟩)

/-- The lower bound is uniform for all inner rescaled coordinates in a compact set. -/
theorem paired_heat_gap {s : Set ℝ} (hs : IsCompact s) (hne : s.Nonempty) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ s,
      c ≤ |(heatPoly (-1) n).eval x| + |(heatPoly (-1) (n+1)).eval x| := by
  let f (x : ℝ) := |(heatPoly (-1) n).eval x| + |(heatPoly (-1) (n+1)).eval x|
  have hcont : Continuous f :=
    (heatPoly (-1) n).continuous.abs.add (heatPoly (-1) (n+1)).continuous.abs
  obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn hne hcont.continuousOn
  refine ⟨f x, ?_, fun y hy => hmin hy⟩
  change 0 < |(heatPoly (-1) n).eval x| + |(heatPoly (-1) (n+1)).eval x|
  by_contra! h
  apply no_common_heat_root (t := -1) (by norm_num) n x
  constructor <;> apply abs_eq_zero.mp <;>
    linarith [abs_nonneg ((heatPoly (-1) n).eval x),
              abs_nonneg ((heatPoly (-1) (n+1)).eval x)]

/-- The time derivative really is the second space derivative at every real time.
The coefficient recursion is not merely a choice of normalization for the roots. -/
theorem heatPoly_time_derivative (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun s => (heatPoly s n).eval x)
      ((derivative (derivative (heatPoly t n))).eval x) t := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using (hasDerivAt_const t (1:ℝ))
  | one => simpa [heatPoly_succ] using (hasDerivAt_const t x)
  | more n ih₀ ih₁ =>
    have h := (ih₁.const_mul x).add
      (((((hasDerivAt_id t).const_mul 2).mul_const ((n:ℝ)+1))).mul ih₀)
    convert h using 1
    · ext s; exact heatPoly_two_step s x n
    · rw [heatPoly_succ t (n+1), derivative_heatPoly t n]
      simp [derivative_mul, derivative_heatPoly]
      ring

theorem heatPoly_heat_equation (n : ℕ) (x t : ℝ) :
    deriv (fun s => (heatPoly s n).eval x) t =
      deriv (fun y => deriv (fun z => (heatPoly t n).eval z) y) x := by
  rw [(heatPoly_time_derivative n x t).deriv]
  simp only [Polynomial.deriv]

theorem heatPoly_parabolic_scaling (n : ℕ) (r x t : ℝ) :
    (heatPoly (r^2*t) n).eval (r*x) = r^n * (heatPoly t n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [heatPoly_succ]
  | more n ih₀ ih₁ =>
    rw [heatPoly_two_step, heatPoly_two_step t, ih₀, ih₁]
    simp only [pow_succ]
    ring

/-- The local leading pair stays nonzero with exactly the weaker of the two
parabolic powers, uniformly on the chosen compact rescaled set. -/
theorem paired_heat_parabolic_lower {s : Set ℝ} (hs : IsCompact s) (hne : s.Nonempty)
    (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ s, ∀ r : ℝ, 0 < r → r ≤ 1 →
      c*r^(n+1) ≤ |(heatPoly (-(r^2)) n).eval (r*x)| +
        |(heatPoly (-(r^2)) (n+1)).eval (r*x)| := by
  obtain ⟨c, hc, hgap⟩ := paired_heat_gap hs hne n
  refine ⟨c, hc, ?_⟩
  intro x hx r hr hr1
  rw [show -(r^2) = r^2*(-1) by ring, heatPoly_parabolic_scaling,
    heatPoly_parabolic_scaling, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr.le n),
    abs_of_nonneg (pow_nonneg hr.le (n+1))]
  have hp : r^(n+1) ≤ r^n := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr.le n) hr1
  calc
    c*r^(n+1) ≤ (|(heatPoly (-1) n).eval x| + |(heatPoly (-1) (n+1)).eval x|)*r^(n+1) :=
      mul_le_mul_of_nonneg_right (hgap x hx) (pow_nonneg hr.le _)
    _ ≤ _ := by rw [add_mul, mul_comm _ (r^(n+1)), mul_comm _ (r^(n+1))]; gcongr

end Ricci5
