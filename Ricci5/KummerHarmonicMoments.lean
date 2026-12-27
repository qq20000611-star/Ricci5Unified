import Ricci5.KummerIndependentGram
import Ricci5.PeriodMatrixInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The finite block of the augmented self-dual operator. Its coefficients
are determined by wedge moments, without an assumption on the image of d⁺. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000
open Matrix Metric
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

theorem gram_error (p : Tip → Period) :
    ‖1 - intersection p‖ ≤ 24*‖p‖^2 := by
  have eq : (24:ℝ)*‖p‖^2 = 3*(8*‖p‖^2) := by ring
  rw [eq]
  apply Ricci5.PeriodMoments.norm_le_three_of_entries (by positivity)
  intro i j
  have le (b : Tip) (k : Fin 3) : |p b k| ≤ ‖p‖ :=
    (norm_le_pi_norm (p b) k).trans (norm_le_pi_norm p b)
  simp only [Matrix.sub_apply,intersection,sub_sub_cancel,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have e : |∑ b, p b i * p b j| ≤ ∑ _ : Tip, ‖p‖^2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul,sq]
    exact mul_le_mul (le b i) (le b j) (abs_nonneg _) (norm_nonneg _)
  have card : Fintype.card Tip = 16 := by decide
  simp only [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,Nat.cast_ofNat] at e
  linarith

theorem gram_inverse {p : Tip → Period} (hp : ‖p‖ ≤ 1/8) :
    (intersection p).det ≠ 0 ∧ ‖(intersection p)⁻¹‖ ≤ 2 := by
  have small : ‖1 - 1 * intersection p‖ ≤ 1/2 := by
    rw [one_mul]
    exact (gram_error p).trans (by nlinarith [norm_nonneg p])
  simpa using Ricci5.PeriodMoments.inverse_of_left_defect (intersection p) 1 small

def moment (f : Resolved → Period) : Period := fun i => ∫ y, f y i ∂flatMeasure

def basisTerm (M : IndependentMarking) (v : Period) (y : Resolved) : Period :=
  (M.wedgeDensity y) *ᵥ v

theorem basis_moment (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (v : Period) :
    (∀ i, Integrable (fun y => M.basisTerm v y i) flatMeasure) ∧
    moment (M.basisTerm v) = intersection p *ᵥ v := by
  have terms (i j : Fin 3) (_ : j ∈ Finset.univ) :
      Integrable (fun y => M.wedgeDensity y i j * v j) flatMeasure :=
    (M.wedge_integral h i j).1.mul_const _
  refine ⟨fun i => integrable_finsetSum _ (terms i),?_⟩
  funext i
  simp only [moment,basisTerm,mulVec,dotProduct,integral_finsetSum _ (terms i),
    integral_mul_const, (M.wedge_integral h i _).2]

def harmonicCoeff (p : Tip → Period) (f : Resolved → Period) :=
  (intersection p)⁻¹ *ᵥ moment f

theorem zero_moment_iff (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) {f : Resolved → Period}
    (hf : ∀ i, Integrable (fun y => f y i) flatMeasure) (v : Period) :
    moment (f - M.basisTerm v) = 0 ↔ v = harmonicCoeff p f := by
  have split : moment (f - M.basisTerm v) = moment f - intersection p *ᵥ v := by
    rw [← (M.basis_moment h v).2]
    funext i
    exact integral_sub (hf i) ((M.basis_moment h v).1 i)
  have hu := isUnit_iff_ne_zero.mpr (gram_inverse hp).1
  rw [split, sub_eq_zero]
  constructor
  · intro hv
    rw [harmonicCoeff,hv,mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,one_mulVec]
  · rintro rfl
    rw [harmonicCoeff,mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,one_mulVec]

theorem coeff_bound {p : Tip → Period} (hp : ‖p‖ ≤ 1/8) (f : Resolved → Period) :
    ‖harmonicCoeff p f‖ ≤ 2 * ‖moment f‖ :=
  (Matrix.linfty_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right (gram_inverse hp).2 (norm_nonneg _))

end Ricci5.Kummer.Forms.IndependentMarking
