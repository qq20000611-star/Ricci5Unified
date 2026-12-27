import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Algebra at the coupled fixed point, with three exceptional period modes. -/

namespace Ricci5
open Matrix

/-- Off the moment slice the projection is D(ξ+μ)-F. At a fixed point μ=0.
Invertibility is needed for the matrix of the actual tests versus multipliers. -/
theorem eliminate_period_multipliers {E P : Type*} [AddCommGroup E] [Module ℝ E]
    [AddGroup P] (embed : (Fin 3 → ℝ) →ₗ[ℝ] E)
    (project : E →ₗ[ℝ] (Fin 3 → ℝ)) (gram : Matrix (Fin 3) (Fin 3) ℝ)
    (hgram : ∀ v, project (embed v) = gram.mulVec v) (hdet : gram.det ≠ 0)
    (D : P → (Fin 3 → ℝ)) {ξ μ : P} {F Λ : Fin 3 → ℝ} {residual : E}
    (hres : residual = embed Λ) (hproj : project residual = D (ξ+μ) - F)
    (hmoment : μ = 0) (hphase : D ξ = F) : Λ = 0 ∧ residual = 0 := by
  have hzero : gram.mulVec Λ = 0 := by
    rw [← hgram, ← hres, hproj, hmoment, add_zero, hphase, sub_self]
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    (gram.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
  have hΛ : Λ = 0 := hinj (by simpa only [Matrix.mulVec_zero] using hzero)
  exact ⟨hΛ, by rw [hres, hΛ, map_zero]⟩

end Ricci5
