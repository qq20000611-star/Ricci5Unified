import Ricci5.KummerPatchHomothety

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Under a common homothety the factor in the covariant divergence
is cancelled by the inverse metric. The trace agrees as a function,
so its spatial derivative also agrees. -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Change
open LocalMetric LocalMetric.ShiftedSlice

theorem bianchi_homothety (g T : SecondOrder.MetricField) (x : E) {c : ℝ} (hc : 0 < c) :
    bianchi (fun y => c • g y) (fun y => c • T y) x = bianchi g T x := by
  have inv (y : E) : (c • g y)⁻¹ = c⁻¹ • (g y)⁻¹ := by
    by_cases h : IsUnit (g y).det
    · let := invertibleOfNonzero hc.ne'
      simpa only [invOf_eq_inv] using! Matrix.inv_smul (g y) c h
    · have hn : ¬ IsUnit (c • g y).det := by
        have hz : (g y).det = 0 := by simpa only [isUnit_iff_ne_zero,not_not] using h
        simp [hz]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hn,Matrix.nonsing_inv_apply_not_isUnit _ h,
        smul_zero]
  have tr : fibreTrace (fun y => c • g y) (fun y => c • T y) = fibreTrace g T := by
    funext y
    rw [fibreTrace,inv,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
    rfl
  have nab (i j k : I) : nablaTensor (fun y => c • g y) (fun y => c • T y) x i j k =
      c * nablaTensor g T x i j k := by
    simp only [nablaTensor,Matrix.smul_apply,smul_eq_mul,partial_scale,christoffel_scale g hc.ne',
      mul_sub,Finset.mul_sum]
    simp only [mul_left_comm c]
  funext j
  rw [bianchi,tr,bianchi]
  simp only [fibreDiv,inv,nab,Matrix.smul_apply,smul_eq_mul,mul_mul_mul_comm c⁻¹ _ c,
    inv_mul_cancel₀ hc.ne',one_mul]

end Ricci5.Kummer.Schauder.SecondOrder.Change
