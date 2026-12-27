import Ricci5.KummerCanonicalForm
import Ricci5.KummerMetricRigidity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A Hermitian coframe on each affine chart of the resolved cap. It extends
across the zero section and transforms by the actual differential of the
degree −2 transition. The formulas have the Euclidean normalization. -/
noncomputable section
open Set Function
namespace Ricci5.Kummer.CapMetric
open CanonicalForm MetricRigidity

def weight (s : ℂ) : ℝ := 1+Complex.normSq s
def radiusSq (p : C2) : ℝ := ‖p.2‖*weight p.1

theorem weight_pos (s : ℂ) : 0<weight s := by unfold weight; linarith [Complex.normSq_nonneg s]
theorem weight_inv {s : ℂ} (hs : s≠0) : weight s⁻¹=weight s/Complex.normSq s := by
  have hn := (Complex.normSq_pos.mpr hs).ne'
  rw [weight,weight,Complex.normSq_inv]
  field_simp
  ring

theorem radiusSq_change {p : C2} (hp : p.1≠0) : radiusSq (affineChange p)=radiusSq p := by
  change ‖p.1^2*p.2‖*weight p.1⁻¹=_
  rw [norm_mul,norm_pow,weight_inv hp,← Complex.normSq_eq_norm_sq]
  unfold radiusSq
  field_simp [(Complex.normSq_pos.mpr hp).ne']

/-- The vertical one-form is h dk + 2 k conj(s) ds, with h=1+|s|². -/
def coefficient (p : C2) : ℂ := 2*p.2*star p.1
def vertical (p v : C2) : ℂ := (weight p.1 : ℂ)*v.2+coefficient p*v.1

theorem complex_weight (s : ℂ) : (weight s : ℂ)=1+star s*s := by
  rw [weight,Complex.ofReal_add,Complex.ofReal_one,Complex.normSq_eq_conj_mul_self]
  rfl

theorem vertical_change {p : C2} (hp : p.1≠0) (v : C2) :
    vertical (affineChange p) (fderiv ℂ affineChange p v) =
      (p.1^2/(Complex.normSq p.1 : ℂ))*vertical p v := by
  rw [change_derivative hp]
  change (weight p.1⁻¹ : ℂ)*(p.1^2*v.2+p.2*(2*p.1*v.1))+
    (2*(p.1^2*p.2)*star p.1⁻¹)*(-(p.1^2)⁻¹*v.1) = _
  rw [weight_inv hp,Complex.ofReal_div,vertical,complex_weight,Complex.normSq_eq_conj_mul_self]
  change _=(p.1^2/(star p.1*p.1))*((1+star p.1*p.1)*v.2+2*p.2*star p.1*v.1)
  have hstar : star p.1≠0 := by simpa using hp
  simp only [star_inv₀]
  field_simp [hp,hstar]
  simp only [show (starRingEnd ℂ) p.1=star p.1 by rfl]
  ring

theorem phase_norm {s : ℂ} (hs : s≠0) : Complex.normSq (s^2/(Complex.normSq s : ℂ))=1 := by
  rw [map_div₀,map_pow,Complex.normSq_ofReal]
  field_simp [(Complex.normSq_pos.mpr hs).ne']

def energy (Q D : ℝ) (p v : C2) : ℝ :=
  Q/(weight p.1)^2 * Complex.normSq v.1 + D/(4*Q) * Complex.normSq (vertical p v)

theorem energy_change (Q D : ℝ) {p : C2} (hp : p.1≠0) (v : C2) :
    energy Q D (affineChange p) (fderiv ℂ affineChange p v) = energy Q D p v := by
  simp only [energy,vertical_change hp,Complex.normSq_mul,phase_norm hp,one_mul]
  congr 1
  rw [change_derivative hp]
  change Q/(weight p.1⁻¹)^2*Complex.normSq (-(p.1^2)⁻¹*v.1)=_
  rw [weight_inv hp,Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_inv,map_pow]
  field_simp [(Complex.normSq_pos.mpr hp).ne',(weight_pos p.1).ne']

/-- Matrix in the (s,k) chart, with energy A |ds|²+B |h dk+c ds|². -/
def coframeMatrix (A B h : ℝ) (c : ℂ) : Form where
  a := A+B*Complex.normSq c
  b := B*h^2
  off := ((B*h : ℝ) : ℂ)*star c

theorem coframe_determinant (A B h : ℝ) (c : ℂ) :
    (coframeMatrix A B h c).determinant=A*B*h^2 := by
  change (A+B*Complex.normSq c)*(B*h^2)-Complex.normSq (((B*h:ℝ):ℂ)*star c)=_
  rw [Complex.normSq_mul,Complex.normSq_ofReal]
  change _-((B*h)*(B*h))*Complex.normSq ((starRingEnd ℂ) c)=_
  rw [Complex.normSq_conj]
  ring

def matrix (Q D : ℝ) (p : C2) : Form :=
  coframeMatrix (Q/(weight p.1)^2) (D/(4*Q)) (weight p.1) (coefficient p)

theorem determinant_matrix {Q : ℝ} (hQ : Q≠0) (D : ℝ) (p : C2) :
    (matrix Q D p).determinant=D/4 := by
  rw [matrix,coframe_determinant]
  field_simp [hQ,(weight_pos _).ne']

theorem positive_matrix {Q D : ℝ} (hQ : 0<Q) (hD : 0<D) (p : C2) : (matrix Q D p).positive := by
  constructor
  · change 0<Q/(weight p.1)^2 + D/(4*Q)*Complex.normSq (coefficient p)
    exact add_pos_of_pos_of_nonneg (div_pos hQ (sq_pos_of_pos (weight_pos _)))
      (mul_nonneg (by positivity) (Complex.normSq_nonneg _))
  · rw [determinant_matrix hQ.ne']; positivity

/-- On the zero section the off-diagonal term vanishes identically. -/
theorem bolt_matrix (Q D : ℝ) (s : ℂ) :
    matrix Q D (s,0)=⟨Q/(weight s)^2,D/(4*Q)*(weight s)^2,0⟩ := by
  apply Form.ext <;> simp [matrix,coframeMatrix,coefficient]

end Ricci5.Kummer.CapMetric
