import Ricci5.KummerInverseVariation

/-! Smooth inversion of a path on fixed normed spaces. Completeness of
the domain suffices, since the inverse at a point identifies the two spaces. -/
namespace Ricci5.Kummer.RealGeometry

theorem smooth_inverse_path {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set ℝ} {A : ℝ → X →L[ℝ] Y}
    (hu : IsOpen U) (sm : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (inv : ∀ b ∈ U, ∃ T : Y ≃L[ℝ] X, A b = T.symm.toContinuousLinearMap) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun b => (A b).inverse) U ∧
      ∀ b ∈ U, HasDerivAt (fun t => (A t).inverse)
        (-((A b).inverse.comp ((deriv A b).comp (A b).inverse))) b := by
  have unit (b : ℝ) (hb : b ∈ U) : (A b).IsInvertible := by
    obtain ⟨T,hT⟩ := inv b hb
    exact ⟨T.symm,hT.symm⟩
  have localSm (b : ℝ) (hb : b ∈ U) : ContDiffAt ℝ (⊤ : ℕ∞) A b :=
    sm.contDiffAt (hu.mem_nhds hb)
  constructor
  · intro b hb
    exact (InverseVariation.inverse_smooth (unit b hb) (localSm b hb)).contDiffWithinAt
  · intro b hb
    exact InverseVariation.inverse_deriv (unit b hb)
      ((localSm b hb).differentiableAt (by simp)).hasDerivAt

end Ricci5.Kummer.RealGeometry
