import Ricci5.KummerScalarHodge
import Ricci5.KummerWirtingerCoordinates
import Ricci5.KummerKahlerBackground
import Ricci5.KummerMetricMeasure

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In every fixed affine or exterior chart of the resolved Kummer surface,
the cofactor of the Hermitian metric has zero antiholomorphic row divergence.
The determinant is strictly positive even on the exceptional curve. -/
noncomputable section
namespace Ricci5.Kummer.Wirtinger
open CanonicalForm CapMetric MetricRigidity

def potentialField (P : BackgroundScale) (i : ChartIndex) : Scalar :=
  pack (fun x => (P.potential i x : ℂ)) (Complex.ofRealCLM.contDiff.comp (P.potential_smooth i))

def hessianEntry (f : Scalar) (j l : Fin 2) := B j (Z l f)

theorem hessian_hermitian {f : Scalar} (realVal : cj f=f) (j l : Fin 2) :
    cj (hessianEntry f j l)=hessianEntry f l j := by
  change cj (W true (axis j) (W false (axis l) f))=W true (axis l) (W false (axis j) f)
  calc
    _ = W false (axis j) (cj (W false (axis l) f)) := (W_cj false _ _).symm
    _ = W false (axis j) (W true (axis l) (cj f)) := congrArg (W false (axis j)) (W_cj true (axis l) f).symm
    _ = _ := by rw [realVal,W_comm]

theorem potential_conj (P : BackgroundScale) (i : ChartIndex) : cj (potentialField P i)=potentialField P i :=
  ext fun p => Complex.conj_ofReal (P.potential i p)

def cofactor (G : Mat) : Mat := ![![G 1 1,-G 0 1],![-G 1 0,G 0 0]]

theorem hessian_cofactor_div (f : Scalar) (i : Fin 2) :
    B 0 (cofactor (hessianEntry f) i 0)+B 1 (cofactor (hessianEntry f) i 1)=0 := by
  have hi : i=0 ∨ i=1 := by omega
  rcases hi with rfl | rfl <;> simp only [cofactor,Matrix.cons_val_zero,Matrix.cons_val_one,hessianEntry,B,W_neg]
  · rw [W_comm true true (axis 0) (axis 1)]; exact add_neg_cancel _
  · rw [W_comm true true (axis 0) (axis 1)]; exact neg_add_cancel _

theorem hessian_energy (P : BackgroundScale) (i : ChartIndex) (p v : C2) :
    (∑ j, ∑ l, component v l * star (component v j) *
      ((hessianEntry (potentialField P i) j l).val p)).re=i.background P.a P.S p v := by
  have e := mixed_levi (potentialField P i) p v
  rw [mixed_decompose] at e
  have mixed (j l : Fin 2) : Z l (B j (potentialField P i))=hessianEntry (potentialField P i) j l :=
    W_comm false true _ _ _
  simp only [Fin.sum_univ_two,add_apply,mul_apply,C_apply,mixed] at e ⊢
  have r : (fun x => ((potentialField P i).val x).re)=P.potential i := rfl
  rw [r,P.potential_realizes_energy] at e
  rw [←e]
  congr 1
  ring

theorem metric_diagonal (P : BackgroundScale) (i : ChartIndex) (p v : C2) :
    (matrixPair (P.chartMatrix i p) v v).re=i.background P.a P.S p v := by
  rw [←chartFrame_square]
  have e : matrixPair (P.chartMatrix i p) v v=(chartFrame P.a P.S i p).pair v v := by
    cases i with
    | window => simp [BackgroundScale.chartMatrix,chartFrame,euclideanFrame,matrixPair,HermitianCoframe.pair]
    | cap => exact background_matrix_pair _ _ _ _ _
  rw [e,HermitianCoframe.diagonal,Complex.ofReal_re]

/-- The diagonal energy determines each entry of the Hermitian matrix,
including the imaginary part of the off-diagonal entry. -/
private theorem recover {U : Fin 2 → Fin 2 → ℂ} (G : Form)
    (herm : ∀ j l, star (U j l)=U l j)
    (diagonal : ∀ v : C2, (∑ j, ∑ l, component v l * star (component v j)*U j l).re=
      (matrixPair G v v).re) (j l : Fin 2) : U j l=G.matrix j l := by
  have d₀ := diagonal (1,0)
  have d₁ := diagonal (0,1)
  have d₂ := diagonal (1,1)
  have d₃ := diagonal (1,Complex.I)
  have h₀ := congrArg Complex.im (herm 0 0)
  have h₁ := congrArg Complex.im (herm 1 1)
  simp only [Complex.star_def,Complex.conj_im] at h₀ h₁
  simp [Fin.sum_univ_two,component,matrixPair,←herm 0 1,Complex.add_re,Complex.mul_re,
    Complex.mul_im] at d₀ d₁ d₂ d₃
  have e₀ : U 0 0=(G.a:ℂ) := Complex.ext d₀ (by simp; linarith)
  have e₁ : U 1 1=(G.b:ℂ) := Complex.ext d₁ (by simp; linarith)
  have e₂ : U 0 1=G.off := by apply Complex.ext <;> linarith
  have hj : j=0 ∨ j=1 := by omega
  have hl : l=0 ∨ l=1 := by omega
  rcases hj with rfl | rfl <;> rcases hl with rfl | rfl
  · exact e₀
  · exact e₂
  · exact (herm 0 1).symm.trans (congrArg star e₂)
  · exact e₁

theorem chart_hessian (P : BackgroundScale) (i : ChartIndex) (p : C2) (j l : Fin 2) :
    ((hessianEntry (potentialField P i) j l).val p)=(P.chartMatrix i p).matrix j l := by
  refine recover (U:=fun j l => (hessianEntry (potentialField P i) j l).val p) (P.chartMatrix i p) ?_ ?_ j l
  · intro j l
    exact congrArg (atPoint p) (hessian_hermitian (potential_conj P i) j l)
  · intro v
    exact (hessian_energy P i p v).trans (metric_diagonal P i p v).symm

theorem chart_hessian_det (P : BackgroundScale) (i : ChartIndex) (p : C2) :
    (det (hessianEntry (potentialField P i))).val p=((P.chartMatrix i p).determinant:ℂ) := by
  simp only [det,sub_apply,mul_apply,chart_hessian]
  exact (Matrix.det_fin_two _).symm.trans (determinant_matrix _)

theorem chart_hessian_det_pos (P : BackgroundScale) (i : ChartIndex) (p : C2) :
    0<(P.chartMatrix i p).determinant := by
  cases i with
  | window => norm_num [BackgroundScale.chartMatrix,Form.determinant]
  | cap => exact (background_positive P.ha P.hS cutoffDerivativeBound_spec.1
        cutoffDerivativeBound_spec.2 P.small p).2

end Ricci5.Kummer.Wirtinger
