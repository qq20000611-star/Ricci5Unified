import Ricci5.PeriodCompactness

/-! The projected forcing and its dependence on the test integrals and inverse matrix. -/
noncomputable section
open scoped InnerProductSpace Matrix.Norms.Operator
namespace Ricci5.PeriodMoments

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Recombine either family in a material basis, allowing different changes of frame. -/
def recombine (U : PeriodMatrix) (q : Fin 3 → H) (i : Fin 3) : H := synthesize q (U i)

theorem pairingMatrix_recombine (U V : PeriodMatrix) (q m : Fin 3 → H) :
    pairingMatrix (recombine U q) (recombine V m) = U * pairingMatrix q m * V.transpose := by
  ext i j
  simp only [pairingMatrix, Matrix.of_apply, recombine, synthesize, LinearMap.coe_mk,
    AddHom.coe_mk, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Solve the three moment equations with the sign convention f + Mλ. -/
def multipliers (A : PeriodMatrix) (b : Coeff) : Coeff := -A⁻¹.mulVec b

theorem multipliers_eq {A : PeriodMatrix} (ha : A.det ≠ 0) (b : Coeff) :
    A.mulVec (multipliers A b) = -b := by
  rw [multipliers, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha), Matrix.one_mulVec]

theorem multipliers_norm (A : PeriodMatrix) (b : Coeff) :
    ‖multipliers A b‖ ≤ ‖A⁻¹‖*‖b‖ := by
  rw [multipliers, norm_neg]
  exact Matrix.linfty_opNorm_mulVec _ _

/-- Modulus bound for the multiplier. It applies to a rescaled Hölder distance as well. -/
theorem multipliers_difference {A B : PeriodMatrix} {K : ℝ} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (haK : ‖A⁻¹‖ ≤ K) (hbK : ‖B⁻¹‖ ≤ K) (u v : Coeff) :
    ‖multipliers A u - multipliers B v‖ ≤ K*‖u-v‖ + K^2*‖A-B‖*‖v‖ := by
  have diff : A⁻¹.mulVec u - B⁻¹.mulVec v =
      A⁻¹.mulVec (u-v) + (A⁻¹-B⁻¹).mulVec v := by
    rw [Matrix.mulVec_sub, Matrix.sub_mulVec]
    abel
  have hK := (norm_nonneg A⁻¹).trans haK
  have hmat : ‖A⁻¹-B⁻¹‖ ≤ K^2*‖A-B‖ := calc
    _ ≤ ‖A⁻¹‖*‖A-B‖*‖B⁻¹‖ := inverse_difference ha hb
    _ ≤ K*‖A-B‖*K := by gcongr
    _ = _ := by ring
  unfold multipliers
  rw [neg_sub_neg, norm_sub_rev, diff]
  exact (norm_add_le _ _).trans (add_le_add
    ((Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right haK (norm_nonneg _)))
    ((Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hmat (norm_nonneg _))))

/-- Add the unique combination of multipliers that kills the three fibre tests. -/
def projected (q m : Fin 3 → H) (f : H) : H :=
  f + synthesize m (multipliers (pairingMatrix q m) (testMap q f))

theorem test_projected {q m : Fin 3 → H} (hd : (pairingMatrix q m).det ≠ 0) (f : H) :
    testMap q (projected q m f) = 0 := by
  rw [projected, map_add, test_synthesize, multipliers_eq hd, add_neg_cancel]

theorem multipliers_unique {q m : Fin 3 → H} (hd : (pairingMatrix q m).det ≠ 0)
    (f : H) {v : Coeff} (hz : testMap q (f + synthesize m v) = 0) :
    v = multipliers (pairingMatrix q m) (testMap q f) := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((pairingMatrix q m).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
  rw [multipliers_eq hd]
  rw [map_add,test_synthesize] at hz
  calc
    _ = -(testMap q f) + (testMap q f + (pairingMatrix q m).mulVec v) := by abel
    _ = _ := by rw [hz, add_zero]

theorem projected_of_zero {q m : Fin 3 → H} {f : H} (h : testMap q f = 0) :
    projected q m f = f := by simp [projected, h, multipliers]

theorem projected_idempotent {q m : Fin 3 → H} (hd : (pairingMatrix q m).det ≠ 0) (f : H) :
    projected q m (projected q m f) = projected q m f :=
  projected_of_zero (test_projected hd f)

end Ricci5.PeriodMoments
