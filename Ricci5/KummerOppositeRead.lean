import Ricci5.KummerOppositeReadNormal
import Ricci5.KummerSchauderPatch
import Ricci5.KummerCapDerivativeLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A normalized covector read in the opposite affine chart is decoded,
pulled back by the moving transition, then evaluated in the same frozen
frame at both endpoints. Real row extraction preserves operator norm
bounds for values and differences up to a universal constant. -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight EHMaximum.RealChart Schauder
open Concentration Concentration.Physical Concentration.Physical.CutMetric

private def oppositeDecode : E →L[ℝ] C2 :=
  let pair (j k : I) : E →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj j).prod (-(ContinuousLinearMap.proj k)))
  (pair 0 1).prod (pair 2 3)

private def oppositeRows : C2 →L[ℝ] E :=
  let a := ContinuousLinearMap.fst ℝ ℂ ℂ
  let b := ContinuousLinearMap.snd ℝ ℂ ℂ
  let c := Complex.reCLM.comp b
  let d := Complex.imCLM.comp b
  ContinuousLinearMap.pi (fun j : I =>
    ![Complex.reCLM.comp a,-(Complex.imCLM.comp a),c+c,-(d+d)] j)

def oppositeRow (D : C2 →L[ℂ] C2) (j : I) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (oppositeRows.comp ((D.restrictScalars ℝ).comp oppositeDecode))

theorem oppositeRow_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (D F : C2 →L[ℂ] C2) (j : I),
      ‖oppositeRow D j‖ ≤ C * ‖D‖ ∧
      ‖oppositeRow D j - oppositeRow F j‖ ≤ C * ‖D - F‖ := by
  let C := ‖oppositeRows‖ * ‖oppositeDecode‖ + 1
  have hC : 0 < C := by unfold C; positivity
  have norm (D : C2 →L[ℂ] C2) (j : I) : ‖oppositeRow D j‖ ≤ C * ‖D‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    refine (norm_le_pi_norm (oppositeRows (D (oppositeDecode v))) j).trans ?_
    have a := (D.le_opNorm (oppositeDecode v)).trans
      (mul_le_mul_of_nonneg_left (oppositeDecode.le_opNorm v) (norm_nonneg _))
    have b := (oppositeRows.le_opNorm (D (oppositeDecode v))).trans
      (mul_le_mul_of_nonneg_left a (norm_nonneg _))
    refine b.trans ?_
    rw [mul_left_comm ‖D‖,← mul_assoc ‖oppositeRows‖,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
      (norm_nonneg _)
  refine ⟨C,hC,fun D F j => ⟨norm D j,?_⟩⟩
  have sub : oppositeRow D j - oppositeRow F j = oppositeRow (D-F) j := by
    apply ContinuousLinearMap.ext
    intro v
    change oppositeRows (D (oppositeDecode v)) j - oppositeRows (F (oppositeDecode v)) j =
      oppositeRows (D (oppositeDecode v) - F (oppositeDecode v)) j
    rw [map_sub]
    rfl
  rw [sub]
  exact norm _ _

theorem oppositeRow_eval (p : C2) (D : C2 →L[ℂ] C2) (w : C2 → C2) (z : C2) (j : I) :
    oppositeRow ((CenteredCap.adapted p).dual.comp D) j (asReal w (coord z)) =
      frameValues p (D (w z)) j := by
  change oppositeRows ((CenteredCap.adapted p).dual (D
    (Concentration.readReal (asReal w (coord z))))) j = _
  rw [asReal,ContinuousLinearEquiv.symm_apply_apply,read_coeff]
  fin_cases j <;> rfl

theorem opposite_read {P : BackgroundScale} {b : Tip} {i k : Bool} {p : C2}
    {x : E} (ne : k ≠ i) (nz : (CenteredCap.location p x).1 ≠ 0)
    (dom : CapHodgeScale.linear P.a (CenteredCap.location p x) ∈ affineDomain)
    (q : C2) (ν : ℝ) (u : OneForm) (j : I) :
    coreReal P (-ν) b i p u j x =
      oppositeRow ((CenteredCap.adapted p).dual.comp
        (HodgeOverlap.transition (CenteredCap.location p x)).dual) j
        ((SchauderPatch.cap b k q).read P ν u (coord (affineChange (CenteredCap.location p x)))) := by
  let z := CenteredCap.location p x
  change capVector p (capNormal P.a (-ν) u b i) x j =
    oppositeRow _ j (asReal (capNormal P.a (-ν) u b k) (coord (affineChange z)))
  rw [cap_vector_value,opposite_normal ne P.a (-ν) u b nz dom,oppositeRow_eval]
  rfl

end Ricci5.Kummer.RealGeometry
