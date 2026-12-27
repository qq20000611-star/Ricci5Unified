import Ricci5.KummerHodgeAffineSymbol
import Ricci5.KummerComplexAtlas

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The pullback of a local one-form by the nonlinear overlap F(s,k) =
(1/s,s²k). Differentiating the moving Jacobian contributes a holomorphic
symmetric matrix. Both first-order Hodge rows kill this term exactly. -/
noncomputable section
namespace Ricci5.Kummer.HodgeOverlap
open CanonicalForm Wirtinger ChartCompactness HodgeAffine

def transition (p : C2) : Frame := ⟨-(p.1^2)⁻¹,2*p.1*p.2,p.1^2⟩
def pull (w : C2 → C2) (p : C2) : C2 := (transition p).dual (w (affineChange p))

theorem tangent_eq {p : C2} (hp : p.1≠0) :
    (transition p).tangent=fderiv ℂ affineChange p := by
  apply ContinuousLinearMap.ext
  intro v
  rw [Frame.tangent_apply,change_derivative hp]
  apply Prod.ext <;> dsimp [transition]
  ring

theorem change_hasDeriv {p : C2} (hp : p.1≠0) :
    HasFDerivAt affineChange (transition p).tangent p := by
  rw [tangent_eq hp]
  exact ((affineChange_analytic hp).differentiableAt (by simp)).hasFDerivAt

theorem det_transition {p : C2} (hp : p.1≠0) :
    (transition p).base*(transition p).fibre= -1 := by simp [transition,hp]

private def symmetricMap (A B : ℂ) : C2 →L[ℂ] C2 :=
  (A • ContinuousLinearMap.fst ℂ ℂ ℂ+B • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (B • ContinuousLinearMap.fst ℂ ℂ ℂ)

private theorem comp_add (v u : C2) (j : Fin 2) : component (v+u) j=component v j+component u j := by
  fin_cases j <;> rfl

private theorem comp_smul (c : ℂ) (v : C2) (j : Fin 2) : component (c • v) j=c*component v j := by
  fin_cases j <;> rfl

private theorem jet_add (b : Bool) (i j : Fin 2) (D L : C2 →L[ℝ] C2) :
    wirtingerJet b i j (D+L)=wirtingerJet b i j D+wirtingerJet b i j L := by
  simp only [wirtingerJet,ContinuousLinearMap.add_apply,comp_add]; ring

private theorem complex_jet (b : Bool) (L : C2 →L[ℂ] C2) (i j : Fin 2) :
    wirtingerJet b i j (L.restrictScalars ℝ)=if b then 0 else component (L (axis i)) j := by
  simp only [wirtingerJet,ContinuousLinearMap.coe_restrictScalars',map_smul,comp_smul]
  cases b <;> simp [sign,←mul_assoc,Complex.I_mul_I]
  ring

private theorem rows_add_symmetric (H : Fin 2 → Fin 2 → ℂ) (D : C2 →L[ℝ] C2) (A B : ℂ) :
    hodgeRows H (D+(symmetricMap A B).restrictScalars ℝ)=hodgeRows H D := by
  simp [hodgeRows,jet_add,complex_jet,component,symmetricMap,axis]

private theorem pull_derivative {p : C2} (hp : p.1≠0) {w : C2 → C2}
    (hw : DifferentiableAt ℝ w (affineChange p)) :
    fderiv ℝ (pull w) p=(transition p).jet (fderiv ℝ w (affineChange p))+
      (symmetricMap (2/p.1^3*(w (affineChange p)).1+2*p.2*(w (affineChange p)).2)
        (2*p.1*(w (affineChange p)).2)).restrictScalars ℝ := by
  have u := hasFDerivAt_fst (𝕜:=ℂ) (p:=p)
  have v := hasFDerivAt_snd (𝕜:=ℂ) (p:=p)
  have a := (((hasDerivAt_inv (pow_ne_zero 2 hp)).comp_hasFDerivAt p (u.pow 2)).neg).restrictScalars ℝ
  have b := ((u.const_mul (2:ℂ)).fun_mul v).restrictScalars ℝ
  have c := (u.pow 2).restrictScalars ℝ
  have W := hw.hasFDerivAt.comp p ((change_hasDeriv hp).restrictScalars ℝ)
  have w₀ := (hasFDerivAt_fst (𝕜:=ℝ) (p:=w (affineChange p))).comp p W
  have w₁ := (hasFDerivAt_snd (𝕜:=ℝ) (p:=w (affineChange p))).comp p W
  have deriv := (((a.fun_mul w₀).add (b.fun_mul w₁)).prodMk (c.fun_mul w₁)).fderiv
  refine deriv.trans ?_
  apply ContinuousLinearMap.ext
  intro tv
  apply Prod.ext <;>
    simp [symmetricMap,Frame.jet,Frame.dual_apply,transition,two_mul,
      ContinuousLinearMap.coe_restrictScalars'] <;> field_simp [hp]
  ring

theorem pull_rows {p : C2} (hp : p.1≠0) {w : C2 → C2}
    (hw : DifferentiableAt ℝ w (affineChange p)) (H : Fin 2 → Fin 2 → ℂ) :
    hodgeRows H (fderiv ℝ (pull w) p)=hodgeRows H ((transition p).jet (fderiv ℝ w (affineChange p))) := by
  rw [pull_derivative hp hw,rows_add_symmetric]

end Ricci5.Kummer.HodgeOverlap
