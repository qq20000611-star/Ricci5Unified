import Ricci5.KummerMetricRigidity
import Ricci5.KummerPotentialHermitian
import Mathlib.LinearAlgebra.Matrix.PosDef

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Real ellipticity of the exact difference equation for two complex
Monge–Ampère two-jets in complex dimension two. -/
noncomputable section
open Matrix Set Function
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric MetricRigidity

abbrev RealJet := C2 →L[ℝ] C2 →L[ℝ] ℝ
def jetEntry (H : RealJet) (i j : Fin 4) := H (oriented i) (oriented j)

def leviJet (H : RealJet) : Form :=
  ⟨(jetEntry H 1 1+jetEntry H 0 0)/4,(jetEntry H 3 3+jetEntry H 2 2)/4,
   ⟨(jetEntry H 3 1+jetEntry H 0 2)/4,(jetEntry H 2 1-jetEntry H 0 3)/4⟩⟩

def cofactorReal (A : Form) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![A.b,0,-A.off.re,A.off.im; 0,A.b,-A.off.im,-A.off.re;
     -A.off.re,-A.off.im,A.a,0; A.off.im,-A.off.re,0,A.a]

def symbol (A : Form) (x : Fin 4 → ℝ) :=
  A.b*(x 0^2+x 1^2)+A.a*(x 2^2+x 3^2)-
    2*A.off.re*(x 0*x 2+x 1*x 3)+2*A.off.im*(x 0*x 3-x 1*x 2)

theorem symbol_matrix (A : Form) (x : Fin 4 → ℝ) :
    star x ⬝ᵥ (cofactorReal A *ᵥ x)=symbol A x := by
  simp [dotProduct,mulVec,cofactorReal,symbol,Fin.sum_univ_four]; ring

theorem symbol_squares (A : Form) (x : Fin 4 → ℝ) :
    A.a*symbol A x=A.determinant*(x 0^2+x 1^2)+
      (A.a*x 2-A.off.re*x 0-A.off.im*x 1)^2+
      (A.a*x 3+A.off.im*x 0-A.off.re*x 1)^2 := by
  simp only [symbol,Form.determinant,Complex.normSq_apply]; ring

theorem cofactorReal_posDef {A : Form} (h : A.positive) : (cofactorReal A).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    rw [symbol_matrix]
    have ha := h.1
    have hd := h.2
    by_contra! hz
    have e := symbol_squares A x
    have d : 0≤x 0^2+x 1^2 := by positivity
    have p : A.determinant*(x 0^2+x 1^2)=0 := by
      nlinarith only [e,mul_nonpos_of_nonneg_of_nonpos ha.le hz,mul_nonneg hd.le d,
        sq_nonneg (A.a*x 2-A.off.re*x 0-A.off.im*x 1),sq_nonneg (A.a*x 3+A.off.im*x 0-A.off.re*x 1)]
    have z := (mul_eq_zero.mp p).resolve_left hd.ne'
    have z0 : x 0=0 := by nlinarith only [z,sq_nonneg (x 0),sq_nonneg (x 1)]
    have z1 : x 1=0 := by nlinarith only [z,sq_nonneg (x 0),sq_nonneg (x 1)]
    have h23 : x 2^2+x 3^2≤0 := by
      simp only [symbol,z0,z1,zero_pow (by decide : 2≠0),zero_add,zero_mul,mul_zero,sub_zero,add_zero] at hz
      exact nonpos_of_mul_nonpos_right hz ha
    have z2 : x 2=0 := by nlinarith only [h23,sq_nonneg (x 2),sq_nonneg (x 3)]
    have z3 : x 3=0 := by nlinarith only [h23,sq_nonneg (x 2),sq_nonneg (x 3)]
    apply hx; funext i; fin_cases i <;> assumption

def midpoint (A B : Form) : Form := ⟨(A.a+B.a)/2,(A.b+B.b)/2,(A.off+B.off)/2⟩
def subtractForm (A B : Form) : Form := ⟨A.a-B.a,A.b-B.b,A.off-B.off⟩

theorem determinant_difference (A B : Form) :
    A.determinant-B.determinant=mixed (midpoint A B) (subtractForm A B) := by
  simp [Form.determinant,mixed,midpoint,subtractForm,Complex.normSq_apply,Complex.div_re,Complex.div_im]; ring

theorem cofactor_trace (C : Form) (H : RealJet) (sy : ∀ u v, H u v=H v u) :
    4*mixed C (leviJet H)=∑ i, ∑ j, cofactorReal C i j*jetEntry H i j := by
  have ht (i j : Fin 4) : jetEntry H i j=jetEntry H j i := sy _ _
  simp [mixed,leviJet,cofactorReal,Fin.sum_univ_four]
  rw [ht 2 0,ht 3 0,ht 3 1,ht 2 1]
  ring

theorem cofactor_difference_equation (A B : Form) (H : RealJet)
    (sy : ∀ u v, H u v=H v u) (row : subtractForm A B=leviJet H) (det : A.determinant=B.determinant) :
    ∑ i, ∑ j, cofactorReal (midpoint A B) i j*jetEntry H i j=0 := by
  rw [←cofactor_trace _ H sy,←row,←determinant_difference,det,sub_self,mul_zero]

end Ricci5.Kummer.Forms
