import Ricci5.KummerIteratedBounds

/-! Uniform operator-norm bounds for all derivatives of a smooth inverse
family, obtained from the solution estimate with a constant right-hand side. -/
namespace Ricci5.Kummer.RealGeometry

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {U : Set ℝ} {A : ℝ → X →L[ℝ] Y} {T : ℝ → Y →L[ℝ] X} {B : ℝ} {M : ℕ → ℝ}

theorem iterated_inverse_bound (hU : IsOpen U)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U) (ht : ContDiffOn ℝ (⊤ : ℕ∞) T U)
    (eqn : ∀ b ∈ U, ∀ y, A b (T b y) = y)
    (hM : ∀ n b, b ∈ U → ‖iteratedDeriv n A b‖ ≤ M n)
    (inv : ∀ b ∈ U, ∀ x, ‖x‖ ≤ B * ‖A b x‖)
    (n : ℕ) (b : ℝ) (hb : b ∈ U) :
    ‖iteratedDeriv n T b‖ ≤ iteratedSolveCost B M (fun _ => 1) n := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (iteratedSolveCost_nonneg (fun _ => zero_le_one) n)
  intro y
  let ev : (Y →L[ℝ] X) →L[ℝ] X := ContinuousLinearMap.apply ℝ X y
  have jet : iteratedDeriv n (ev ∘ T) b = iteratedDeriv n T b y := by
    rw [iteratedDeriv_eq_iteratedFDeriv,
      ev.iteratedFDeriv_comp_left (ht.contDiffAt (hU.mem_nhds hb)) (by simp)]
    rfl
  rw [← jet]
  refine iterated_solve_bound (f:=fun _ => y) hU hA (ht.clm_apply contDiffOn_const)
    contDiffOn_const (fun z hz => eqn z hz y) hM ?_ inv n b hb
  intro k z _
  rw [iteratedDeriv_const, one_mul]
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

end Ricci5.Kummer.RealGeometry
