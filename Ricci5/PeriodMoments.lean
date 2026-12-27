import Ricci5.Coupling
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Function.L2Space

/-! The three period tests and their multiplier matrix on a fixed reference slice. -/

noncomputable section
open scoped InnerProductSpace
open MeasureTheory
namespace Ricci5.PeriodMoments

abbrev Coeff := Fin 3 → ℝ
abbrev PeriodMatrix := Matrix (Fin 3) (Fin 3) ℝ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Test a tensor against each of the three period modes. -/
def testMap (q : Fin 3 → H) : H →L[ℝ] Coeff :=
  ContinuousLinearMap.pi (fun i => innerSL ℝ (q i))

/-- Insert the three multipliers using their (possibly cut off) modes. -/
def synthesize (m : Fin 3 → H) : Coeff →ₗ[ℝ] H where
  toFun v := ∑ j, v j • m j
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

/-- The test and multiplier families can be different. -/
def pairingMatrix (q m : Fin 3 → H) : PeriodMatrix :=
  Matrix.of (fun i j => ⟪q i, m j⟫_ℝ)

theorem testMap_apply (q : Fin 3 → H) (w : H) (i : Fin 3) :
    testMap q w i = ⟪q i, w⟫_ℝ := rfl

theorem testMap_integral {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (q : Fin 3 → Lp H 2 μ) (w : Lp H 2 μ) (i : Fin 3) :
    testMap q w i = ∫ x, ⟪q i x, w x⟫_ℝ ∂μ := L2.inner_def _ _

theorem test_synthesize (q m : Fin 3 → H) (v : Coeff) :
    testMap q (synthesize m v) = (pairingMatrix q m).mulVec v := by
  funext i
  change ⟪q i, ∑ j, v j • m j⟫_ℝ = _
  simp [pairingMatrix, Matrix.mulVec, dotProduct, inner_sum, real_inner_smul_right, mul_comm]

theorem det_ne_zero_of_independent {q : Fin 3 → H} (hq : LinearIndependent ℝ q) :
    (pairingMatrix q q).det ≠ 0 :=
  ne_of_gt (Matrix.posDef_gram_iff_linearIndependent.mpr hq).det_pos

/-- Apply the coupled residual identity using the actual test and insertion maps. -/
theorem eliminate {P : Type*} [AddGroup P] (q m : Fin 3 → H)
    (hdet : (pairingMatrix q m).det ≠ 0) (D : P → Coeff) {ξ μ : P} {F Λ : Coeff}
    {residual : H} (hres : residual = synthesize m Λ)
    (hproj : testMap q residual = D (ξ+μ) - F) (hzero : μ = 0) (hphase : D ξ = F) :
    Λ = 0 ∧ residual = 0 :=
  eliminate_period_multipliers (synthesize m) (testMap q).toLinearMap (pairingMatrix q m)
    (test_synthesize q m) hdet D hres hproj hzero hphase

end Ricci5.PeriodMoments
