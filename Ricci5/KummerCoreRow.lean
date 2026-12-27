import Ricci5.KummerSchauderPatch
import Ricci5.KummerCapDerivativeLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The centered cap test uses a fixed real row for every source and
background. A bound on the adapted frame controls all four rows. -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight EHMaximum.RealChart Schauder
open Concentration Concentration.Physical Concentration.Physical.CutMetric

private def capDecode : E →L[ℝ] C2 :=
  let pair (j k : I) : E →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj j).prod (-(ContinuousLinearMap.proj k)))
  (pair 0 1).prod (pair 2 3)

private def capRows : C2 →L[ℝ] E :=
  let a := ContinuousLinearMap.fst ℝ ℂ ℂ
  let b := ContinuousLinearMap.snd ℝ ℂ ℂ
  let c := Complex.reCLM.comp b
  let d := Complex.imCLM.comp b
  ContinuousLinearMap.pi (fun j : I =>
    ![Complex.reCLM.comp a,-(Complex.imCLM.comp a),c+c,-(d+d)] j)

private theorem capRows_frame (p w : C2) :
    capRows ((CenteredCap.adapted p).dual w) = frameValues p w := by
  funext j
  fin_cases j <;> rfl

theorem core_row {M : ℝ} (hm : 0 < M) :
    ∃ N : ℝ, 0 < N ∧ ∀ p : C2, ‖(CenteredCap.adapted p).dual‖ ≤ M →
      ∀ j : I, ∃ L : E →L[ℝ] ℝ, ‖L‖ ≤ N ∧
        ∀ (P : BackgroundScale) (b : Tip) (i : Bool) (q : C2) (ν : ℝ) (u : OneForm) (x : E),
        coreReal P (-ν) b i p u j x = L ((SchauderPatch.cap b i q).read P ν u
          (coord (CenteredCap.location p x))) := by
  let N := ‖capRows‖ * (M * ‖capDecode‖) + 1
  have pos : 0 < N := by unfold N; positivity
  refine ⟨N,pos,?_⟩
  intro p hp j
  let D := (CenteredCap.adapted p).dual
  let T := capRows.comp ((D.restrictScalars ℝ).comp capDecode)
  refine ⟨(ContinuousLinearMap.proj j).comp T,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ pos.le
    intro v
    refine (norm_le_pi_norm (T v) j).trans ?_
    have a := (D.le_of_opNorm_le hp (capDecode v)).trans
      (mul_le_mul_of_nonneg_left (capDecode.le_opNorm v) hm.le)
    have b := (capRows.le_opNorm (D (capDecode v))).trans
      (mul_le_mul_of_nonneg_left a (norm_nonneg _))
    rw [← mul_assoc M,← mul_assoc] at b
    exact b.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg v))
  · intro P b i q ν u x
    let w := capNormal P.a (-ν) u b i
    let z := CenteredCap.location p x
    change capVector p w x j = capRows ((CenteredCap.adapted p).dual
      (Concentration.readReal (asReal w (coord z)))) j
    rw [asReal,ContinuousLinearEquiv.symm_apply_apply,read_coeff,capRows_frame,cap_vector_value]

end Ricci5.Kummer.RealGeometry
