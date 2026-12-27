import Ricci5.KummerResolutionMeasure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniqueness test for two Hermitian surface metrics. Pointwise determinants
are compared in the same frame, and the mixed-volume ratio is frame independent.
Equality of their mixed total volume forces equality everywhere when the
measure is positive on open sets. -/
noncomputable section
open Set MeasureTheory Matrix
namespace Ricci5.Kummer.MetricRigidity

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
@[ext] structure Form where
  a : ℝ
  b : ℝ
  off : ℂ
  deriving DecidableEq

def Form.matrix (A : Form) : M2 := !![(A.a : ℂ), A.off; star A.off, (A.b : ℂ)]
def Form.determinant (A : Form) : ℝ := A.a*A.b-Complex.normSq A.off
def Form.positive (A : Form) : Prop := 0<A.a ∧ 0<A.determinant
def mixed (A B : Form) : ℝ :=
  A.a*B.b+A.b*B.a-2*(A.off.re*B.off.re+A.off.im*B.off.im)
def excess (A B : Form) : ℝ := mixed A B/(2*A.determinant)-1

theorem determinant_matrix (A : Form) : A.matrix.det = (A.determinant : ℂ) := by
  rw [Matrix.det_fin_two]
  change (A.a : ℂ)*A.b-A.off*star A.off = _
  apply Complex.ext <;> simp [Form.determinant,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem mixed_determinant (A B : Form) :
    (A.matrix+B.matrix).det-A.matrix.det-B.matrix.det=(mixed A B : ℂ) := by
  rw [Matrix.det_fin_two,determinant_matrix,determinant_matrix]
  change ((A.a:ℂ)+B.a)*((A.b:ℂ)+B.b)-(A.off+B.off)*(star A.off+star B.off)-_-_=_
  apply Complex.ext <;> simp [mixed,Form.determinant,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

def matrixExcess (A B : M2) := ((A+B).det-A.det-B.det)/(2*A.det)-1
theorem excess_matrix (A B : Form) : matrixExcess A.matrix B.matrix = (excess A B : ℂ) := by
  rw [matrixExcess,mixed_determinant,determinant_matrix]
  simp only [excess,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_one]

/-- Congruence in any common invertible complex frame cancels from the ratio. -/
theorem excess_change_frame (A B C : M2) (hc : C.det≠0) :
    matrixExcess (Cᴴ*A*C) (Cᴴ*B*C) = matrixExcess A B := by
  unfold matrixExcess
  rw [← add_mul,←mul_add]
  simp only [Matrix.det_mul, Matrix.det_conjTranspose]
  have hstar : star C.det≠0 := by simpa using hc
  by_cases ha : A.det=0
  · simp [ha]
  · field_simp [hc,hstar,ha]

/-- The right hand side is a sum of three nonnegative squares. -/
theorem excess_squares (A B : Form) (hd : B.determinant=A.determinant) :
    A.a*B.a*(mixed A B-2*A.determinant) =
      A.determinant*(A.a-B.a)^2+(A.a*B.off.re-B.a*A.off.re)^2+(A.a*B.off.im-B.a*A.off.im)^2 := by
  unfold mixed Form.determinant at *
  simp only [Complex.normSq_apply] at *
  linear_combination A.a^2*hd

theorem mixed_rigidity (A B : Form) (ha : A.positive) (hb : B.positive) (hd : B.determinant=A.determinant) :
    0≤excess A B ∧ (excess A B=0 ↔ A=B) := by
  have hₐ := ha.1
  have hᵦ := hb.1
  have hD := ha.2
  have hs := excess_squares A B hd
  have hx : 0≤mixed A B-2*A.determinant := by
    apply (mul_nonneg_iff_of_pos_left (mul_pos hₐ hᵦ)).mp
    rw [hs]
    positivity
  constructor
  · unfold excess
    exact sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith))
  constructor
  · intro he
    have he' : mixed A B=2*A.determinant :=
      (div_eq_one_iff_eq (mul_ne_zero (by norm_num) hD.ne')).mp (sub_eq_zero.mp he)
    rw [he',sub_self,mul_zero] at hs
    have hsum : A.determinant*(A.a-B.a)^2=0 :=
      le_antisymm (by linarith only [hs,sq_nonneg (A.a*B.off.re-B.a*A.off.re),sq_nonneg (A.a*B.off.im-B.a*A.off.im)]) (by positivity)
    have hab : A.a=B.a := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsum).resolve_left hD.ne'))
    have hre : A.a*B.off.re-B.a*A.off.re=0 := sq_eq_zero_iff.mp (le_antisymm
      (by linarith only [hs,hsum,sq_nonneg (A.a*B.off.im-B.a*A.off.im)]) (sq_nonneg _))
    have him : A.a*B.off.im-B.a*A.off.im=0 := sq_eq_zero_iff.mp (le_antisymm
      (by linarith only [hs,hsum,sq_nonneg (A.a*B.off.re-B.a*A.off.re)]) (sq_nonneg _))
    rw [←hab] at hre him
    have hc : B.off=A.off := Complex.ext (mul_left_cancel₀ hₐ.ne' (sub_eq_zero.mp hre))
      (mul_left_cancel₀ hₐ.ne' (sub_eq_zero.mp him))
    unfold Form.determinant at hd
    rw [hc,←hab] at hd
    have heqb : B.b=A.b := mul_left_cancel₀ hₐ.ne' (by linarith only [hd])
    exact Form.ext hab heqb.symm hc.symm
  · rintro rfl
    have e : mixed A A=2*A.determinant := by unfold mixed Form.determinant; rw [Complex.normSq_apply]; ring
    unfold excess
    rw [e,div_self (mul_ne_zero (by norm_num) hD.ne'), sub_self]

/-- The frames used to give A and B may depend on the point. Only their
frame-invariant scalar excess is required to be continuous. -/
theorem equal_of_mixed_volume {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (A B : X → Form)
    (ha : ∀ x, (A x).positive) (hb : ∀ x, (B x).positive)
    (hd : ∀ x, (B x).determinant=(A x).determinant)
    (hc : Continuous (fun x => excess (A x) (B x)))
    (hi : Integrable (fun x => excess (A x) (B x)) μ)
    (he : ∫ x, excess (A x) (B x) ∂μ=0) : A=B := by
  have hr x := mixed_rigidity (A x) (B x) (ha x) (hb x) (hd x)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x => (hr x).1) hi).mp he
  have eq : (fun x => excess (A x) (B x)) = fun _ => 0 := Measure.eq_of_ae_eq hz hc continuous_const
  exact funext fun x => (hr x).2.mp (congrFun eq x)

end Ricci5.Kummer.MetricRigidity
