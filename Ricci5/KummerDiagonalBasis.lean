import Ricci5.KummerPeriodTests
import Ricci5.KummerPeriodLipschitz
import Ricci5.CapInsertionBasis

/-! Weight and Hölder constants for the actual three-by-three
recombination from the marked period calculation. -/
noncomputable section
open Matrix Set
open scoped Matrix.Norms.Operator
namespace Ricci5.PeriodMoments.KummerGraph
variable {B : Type*} [AddCommGroup B] [Module ℝ B]

variable {u v : Coeff} {c d : ℝ}

theorem test_symmetric (c : ℝ) (u : Coeff) : (testMatrix c u)ᵀ=testMatrix c u := by
  rw [testMatrix,transpose_smul,frame,symmetric]

theorem Small.inverse_le (h : Small u) (hc : c≠0) :
    ‖(testMatrix c u)⁻¹‖≤4/|c| := by
  have e : (testMatrix c u)⁻¹=(c*delta u)⁻¹ • (frame u)⁻¹ := by
    apply inv_eq_right_inv
    rw [testMatrix,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (frame_det h.pos)),
      smul_smul,mul_inv_cancel₀ (mul_ne_zero hc h.pos.ne'),one_smul]
  rw [e,norm_smul,Real.norm_eq_abs,abs_inv,abs_mul,abs_of_pos h.pos]
  have a := abs_pos.mpr hc
  have b := h.pos
  apply (mul_le_mul_of_nonneg_left h.frame_inv_le (by positivity : 0≤(|c| *delta u)⁻¹)).trans
  field_simp
  <;> linarith [h.delta_bounds.1]

theorem Change.test_diff (p : Change u v d) (x : Small u) (y : Small v) (c : ℝ) :
    ‖testMatrix c u-testMatrix c v‖≤21*|c| *d := by
  have e : testMatrix c u-testMatrix c v=
      (c*(delta u-delta v)) • frame u+(c*delta v) • (frame u-frame v) := by
    simp only [testMatrix]
    module
  have k := (abs_nonneg _).trans (p 0)
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos y.pos]
  apply (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (p.delta_diff x y) (abs_nonneg c))
      x.frame_le (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left y.delta_bounds.2 (abs_nonneg c))
      (p.frame_diff x y) (norm_nonneg _) (by positivity))).trans_eq
  ring

variable {P : Type*} [PseudoMetricSpace P] {S : Set P} {α L : ℝ}

def diagonalBasis (hc : c≠0) {p : P → Coeff}
    (h : ∀ x∈S, Small (p x)) (l : ∀ x∈S, ∀ y∈S, Change (p x) (p y) (L*dist x y^α)) :
    InsertionBasis S α (4/|c|) (21*|c| *L) where
  V x := testMatrix c (p x)
  rank x hx := test_invertible hc (h x hx).pos
  inverse x hx := by rw [test_symmetric]; exact (h x hx).inverse_le hc
  variation x hx y hy := by
    rw [test_symmetric,test_symmetric]
    exact ((l x hx y hy).test_diff (h x hx) (h y hy) c).trans_eq (by ring)

end Ricci5.PeriodMoments.KummerGraph
