import Ricci5.KummerInverseSmooth

/-! The unique solution operator is smooth on the parameter set, even
when the isomorphisms used for the estimates were chosen pointwise. -/
namespace Ricci5.Kummer.RealGeometry

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set ℝ}

theorem smooth_solution_operator [CompleteSpace X] {A : ℝ → X →L[ℝ] Y} {B : ℝ}
    (hU : IsOpen U) (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (iso : ∀ b ∈ U, ∃ T : Y ≃L[ℝ] X, ‖T.toContinuousLinearMap‖ ≤ B ∧
      ∀ y x, A b x = y ↔ x = T y) :
    ∃ T : ℝ → Y →L[ℝ] X, ContDiffOn ℝ (⊤ : ℕ∞) T U ∧
      (∀ b ∈ U, ∀ y x, A b x = y ↔ x = T b y) ∧
      ∀ b ∈ U, ∀ x, ‖x‖ ≤ B * ‖A b x‖ := by
  have inv : ∀ b ∈ U, ∃ T : Y ≃L[ℝ] X, A b = T.symm.toContinuousLinearMap := by
    intro b hb
    obtain ⟨T,_,sol⟩ := iso b hb
    refine ⟨T, ContinuousLinearMap.ext fun x => ?_⟩
    exact (sol (T.symm x) x).mpr (T.apply_symm_apply x).symm
  refine ⟨fun b => (A b).inverse, (smooth_inverse_path hU hA inv).1, ?_, ?_⟩
  · intro b hb y x
    obtain ⟨T,hT⟩ := inv b hb
    have unit : (A b).IsInvertible := ⟨T.symm,hT.symm⟩
    rw [eq_comm (a := x), unit.inverse_apply_eq, eq_comm]
  · intro b hb x
    obtain ⟨T,hT,sol⟩ := iso b hb
    calc
      ‖x‖ = ‖T (A b x)‖ := congrArg norm ((sol (A b x) x).mp rfl)
      _ ≤ B * ‖A b x‖ := T.toContinuousLinearMap.le_of_opNorm_le hT _

theorem smooth_operator_apply {T : ℝ → Y →L[ℝ] X} {f : ℝ → Y}
    (ht : ContDiffOn ℝ (⊤ : ℕ∞) T U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun b => T b (f b)) U :=
  ht.clm_apply hf

end Ricci5.Kummer.RealGeometry
