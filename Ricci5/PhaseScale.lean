import Ricci5.HeatPolynomials

/-! Two-sided size of the leading terminal phase, including the directions
with zero signed time. The parabolic radius satisfies r² = x² - t for t ≤ 0. -/

noncomputable section
open Set Polynomial
namespace Ricci5

private theorem heat_on_unit_shell_continuous (n : ℕ) :
    Continuous (fun u : ℝ => (heatPoly (u^2-1) n).eval u) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
  | one => simp [heatPoly_succ]; fun_prop
  | more n ih₀ ih₁ =>
    simp_rw [heatPoly_two_step]
    fun_prop

private theorem unit_shell_pair_pos (n : ℕ) (u : ℝ) :
    0 < |(heatPoly (u^2-1) n).eval u| + |(heatPoly (u^2-1) (n+1)).eval u| := by
  by_cases ht : u^2-1 = 0
  · have hu : u ≠ 0 := by rintro rfl; norm_num at ht
    rw [ht, heatPoly_initial, eval_pow, eval_X]
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr (pow_ne_zero _ hu)) (abs_nonneg _)
  · by_contra! h
    apply no_common_heat_root ht n u
    constructor <;> apply abs_eq_zero.mp <;>
      linarith [abs_nonneg ((heatPoly (u^2-1) n).eval u),
        abs_nonneg ((heatPoly (u^2-1) (n+1)).eval u)]

/-- Uniform in every direction up to the terminal time, not just in a cone.
The lower power is n+1 and the upper power is n. -/
theorem heat_pair_radius_bounds (n : ℕ) : ∃ c C : ℝ, 0 < c ∧
    ∀ x t r : ℝ, t ≤ 0 → 0 < r → r ≤ 1 → r^2 = x^2-t →
      c*r^(n+1) ≤ |(heatPoly t n).eval x| + |(heatPoly t (n+1)).eval x| ∧
      |(heatPoly t n).eval x| + |(heatPoly t (n+1)).eval x| ≤ C*r^n := by
  let S (u : ℝ) := |(heatPoly (u^2-1) n).eval u| + |(heatPoly (u^2-1) (n+1)).eval u|
  have hS : Continuous S :=
    (heat_on_unit_shell_continuous n).abs.add (heat_on_unit_shell_continuous (n+1)).abs
  have hne : (Icc (-1:ℝ) 1).Nonempty := ⟨0, by constructor <;> norm_num⟩
  obtain ⟨v, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hS.continuousOn
  obtain ⟨w, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hS.continuousOn
  refine ⟨S v, S w, unit_shell_pair_pos n v, ?_⟩
  intro x t r ht hr hr1 hrt
  let u := x/r
  have hxu : r*u = x := by dsimp [u]; field_simp
  have htu : r^2*(u^2-1) = t := by dsimp [u]; field_simp; nlinarith
  have hu : u ∈ Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [show u = x/r from rfl, abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul]
    simpa only [abs_of_pos hr] using sq_le_sq.mp (show x^2 ≤ r^2 by linarith)
  have hs (k : ℕ) : |(heatPoly t k).eval x| = r^k * |(heatPoly (u^2-1) k).eval u| := by
    have hscale := heatPoly_parabolic_scaling k r u (u^2-1)
    rw [htu, hxu] at hscale
    rw [hscale, abs_mul, abs_of_nonneg (pow_nonneg hr.le k)]
  have hp : r^(n+1) ≤ r^n := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr.le n) hr1
  rw [hs n, hs (n+1)]
  constructor
  · calc
      S v*r^(n+1) ≤ S u*r^(n+1) := mul_le_mul_of_nonneg_right (hmin hu) (pow_nonneg hr.le _)
      _ = r^(n+1)*|(heatPoly (u^2-1) n).eval u| +
          r^(n+1)*|(heatPoly (u^2-1) (n+1)).eval u| := by dsimp [S]; ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ r^n*|(heatPoly (u^2-1) n).eval u| + r^n*|(heatPoly (u^2-1) (n+1)).eval u| := by gcongr
      _ = S u*r^n := by dsimp [S]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hmax hu) (pow_nonneg hr.le _)

/-- An error smaller than half the lower bound preserves the phase gap. -/
theorem perturbed_heat_pair_lower {a b e₁ e₂ G : ℝ}
    (hgap : G ≤ |a|+|b|) (herr : |e₁|+|e₂| ≤ G/2) :
    G/2 ≤ |a+e₁|+|b+e₂| := by
  have ha : |a| ≤ |a+e₁|+|e₁| := by simpa using abs_sub (a+e₁) e₁
  have hb : |b| ≤ |b+e₂|+|e₂| := by simpa using abs_sub (b+e₂) e₂
  linarith

end Ricci5
