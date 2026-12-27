import Ricci5.KummerRealVolumeChart

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The scalar real Hessian trace in holomorphic K3 coordinates. The
factor eight reflects the convention H = (1/2) G⁻¹; the Laplace
normalization is fixed by the ordinary real Euclidean coordinates. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric MetricRigidity Wirtinger

private def xIndex : Fin 2 → Fin 4 := ![0,2]
private def yIndex : Fin 2 → Fin 4 := ![1,3]
private def hess (f : Scalar) (p : C2) (k l : Fin 4) : ℂ :=
  (dir (realAxes k) (dir (realAxes l) f)).val p

private theorem hess_symm (f : Scalar) (p : C2) (k l : Fin 4) :
    hess f p k l=hess f p l k := congrArg (atPoint p) (dir_comm _ _ f)

private def mixed (B : Fin 4 → Fin 4 → ℂ) (b i : Fin 2) : ℂ :=
  B (xIndex b) (xIndex i)+B (yIndex b) (yIndex i)+
  Complex.I*(B (yIndex b) (xIndex i)-B (xIndex b) (yIndex i))

private theorem mixed_eq (f : Scalar) (p : C2) (b i : Fin 2) :
    4*(B b (Z i f)).val p=mixed (hess f p) b i := by
  have hx (k : Fin 2) : realAxes (xIndex k)=axis k := by fin_cases k <;> rfl
  have hy (k : Fin 2) : realAxes (yIndex k)=Complex.I • axis k := by fin_cases k <;> rfl
  simp only [mixed,hess,hx,hy,B,Z,W,dir_mul,dir_add,dir_C,zero_mul,zero_add,
    mul_apply,add_apply,C_apply,sign,Bool.false_eq_true,if_false,if_true]
  linear_combination (norm := ring_nf) -(dir (Complex.I • axis b) (dir (Complex.I • axis i) f)).val p * Complex.I_mul_I

private theorem trace_identity (G : Form) (U : Fin 4 → Fin 4 → ℂ) (sym : ∀ k l, U k l=U l k) :
    (∑ k, ∑ l, (realGram (adjForm G) k l:ℂ)*U k l) =
    ∑ b : Fin 2, ∑ i : Fin 2, (adjForm G).matrix i b*mixed U b i := by
  simp only [Fin.sum_univ_four,Fin.sum_univ_two,mixed,xIndex,yIndex,realGram,adjForm,Form.matrix,
    Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_neg,Complex.ofReal_zero,neg_neg,
    zero_mul,add_zero,zero_add]
  rw [sym 1 0,sym 2 0,sym 3 0,sym 2 1,sym 3 1,sym 3 2]
  apply Complex.ext <;>
    simp [Complex.add_re,Complex.mul_re,Complex.sub_re,
      Complex.add_im,Complex.mul_im,Complex.sub_im] <;> ring

theorem density_inverse_entry (P : BackgroundScale) (i : ChartIndex) (p : C2) (j l : Fin 2) :
    (chartDensity P i*chartInverse P i j l).val p = 1/2*(adjForm (P.chartMatrix i p)).matrix j l := by
  rw [density_times_inverse]
  simp only [mul_apply,C_apply]
  congr 1
  have hj : j=0 ∨ j=1 := by omega
  have hl : l=0 ∨ l=1 := by omega
  rcases hj with rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp only [adjForm,Form.matrix,cofactor,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      neg_apply,chart_hessian,star_neg]

/-- The coordinate numerator for the real Laplace operator in its
nondivergence expression, evaluated on a complex-valued scalar. -/
def realTraceNumerator (P : BackgroundScale) (i : ChartIndex) (f : Scalar) (p : C2) : ℂ :=
  ∑ k, ∑ l, (realGram (adjForm (P.chartMatrix i p)) k l:ℂ)*(dir (realAxes k) (dir (realAxes l) f)).val p

theorem chart_trace_flux (P : BackgroundScale) (i : ChartIndex) (f : Scalar) (p : C2) :
    realTraceNumerator P i f p=8*(barDiv (multiplyVec (chartDensity P i)
      (raise (chartInverse P i) (holGradient f)))).val p := by
  let G := P.chartMatrix i p
  rw [cofactor_flux (chart_cofactor_closed P i)]
  change (∑ k, ∑ l, (realGram (adjForm G) k l:ℂ)*hess f p k l)=_
  rw [trace_identity G _ (hess_symm f p)]
  simp_rw [←mixed_eq f p]
  simp only [Wirtinger.gauge,holGradient,Fin.sum_univ_two,add_apply,mul_apply]
  have hc (j l : Fin 2) : (chartDensity P i).val p*(chartInverse P i j l).val p =
      1/2*(adjForm G).matrix j l := density_inverse_entry P i p j l
  linear_combination (norm := ring_nf)
    -8*(B 0 (Z 0 f)).val p*hc 0 0-8*(B 0 (Z 1 f)).val p*hc 1 0-
    8*(B 1 (Z 0 f)).val p*hc 0 1-8*(B 1 (Z 1 f)).val p*hc 1 1

end Ricci5.Kummer.RealGeometry
