import Ricci5.KummerOppositeRead
import Ricci5.KummerEncodeScale

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The cotangent lift of a normalized complex linear coordinate map uses
its ordinary transpose. As a linear operation on complex matrices, it
controls both the real rows and their differences uniformly. -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm HodgeAffine FibreWeight EHMaximum.RealChart Schauder Concentration

private def liftTranspose (L : C2 →L[ℂ] C2) : C2 →L[ℂ] C2 :=
  let a := ContinuousLinearMap.fst ℂ ℂ ℂ
  let b := ContinuousLinearMap.snd ℂ ℂ ℂ
  let row (v : C2) := v.1 • a + v.2 • b
  (row (L (1,0))).prod (row (L (0,1)))

private theorem liftTranspose_apply (L : C2 →L[ℂ] C2) (w : C2) :
    liftTranspose L w = FibreWeight.coefficients ((covMap w).comp L) := by
  apply Prod.ext <;> simp [liftTranspose,FibreWeight.coefficients,covMap_apply,covPair] <;> ring

private def liftTransposeCLM : (C2 →L[ℂ] C2) →L[ℂ] (C2 →L[ℂ] C2) :=
  LinearMap.toContinuousLinearMap {
    toFun := liftTranspose
    map_add' := by
      intro L F
      apply ContinuousLinearMap.ext
      intro w
      simp [liftTranspose_apply,FibreWeight.coefficients]
    map_smul' := by
      intro c L
      apply ContinuousLinearMap.ext
      intro w
      simp [liftTranspose_apply,FibreWeight.coefficients] }

def liftRow (L : C2 →L[ℂ] C2) (j : I) : E →L[ℝ] ℝ := oppositeRow (liftTransposeCLM L) j

theorem liftRow_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (D F : C2 →L[ℂ] C2) (j : I),
      ‖liftRow D j‖ ≤ C * ‖D‖ ∧ ‖liftRow D j - liftRow F j‖ ≤ C * ‖D - F‖ := by
  obtain ⟨A,hA,row⟩ := oppositeRow_bound
  have bound (L : C2 →L[ℂ] C2) : A * ‖liftTransposeCLM L‖ ≤ (A * ‖liftTransposeCLM‖ + 1) * ‖L‖ := by
    apply (mul_le_mul_of_nonneg_left (liftTransposeCLM.le_opNorm L) hA.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  refine ⟨A * ‖liftTransposeCLM‖ + 1,by positivity,?_⟩
  intro D F j
  obtain ⟨a,b⟩ := row (liftTransposeCLM D) (liftTransposeCLM F) j
  rw [← map_sub] at b
  exact ⟨a.trans (bound D),b.trans (bound _)⟩

theorem liftRow_eval {i : Bool} {p a : C2} {L : C2 →L[ℂ] C2}
    (der : (fderiv ℂ (encodeFlat i) a).comp L = (CenteredCap.adapted p).tangent)
    (w : C2) (j : I) :
    liftRow L j (coeff (encodeCov i a w)) = frameValues p w j := by
  have eq : liftTranspose L (encodeCov i a w) = (CenteredCap.adapted p).dual w := by
    rw [liftTranspose_apply]
    have pair (v : C2) : covPair
        (FibreWeight.coefficients ((covMap (encodeCov i a w)).comp L)) v =
        covPair ((CenteredCap.adapted p).dual w) v := by
      rw [coefficients_eval,ContinuousLinearMap.comp_apply,covMap_apply,
        encodeCov,coefficients_eval,ContinuousLinearMap.comp_apply,covMap_apply,
        Frame.pair,← der,ContinuousLinearMap.comp_apply]
    exact Prod.ext (by simpa [covPair] using pair (1,0)) (by simpa [covPair] using pair (0,1))
  let rows (z : C2) : E := ![z.1.re,-z.1.im,z.2.re+z.2.re,-(z.2.im+z.2.im)]
  have ev (z : C2) : liftRow L j (coeff z) = rows (liftTranspose L (Concentration.readReal (coeff z))) j := by
    fin_cases j <;> rfl
  rw [ev,read_coeff,eq]
  rfl

end Ricci5.Kummer.RealGeometry
