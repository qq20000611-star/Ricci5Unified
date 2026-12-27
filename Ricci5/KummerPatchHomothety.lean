import Ricci5.KummerRoughSystem
import Ricci5.FibreRoughHomothety

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Constant metric factors in a change of rescaled charts.
The rough operator identity holds pointwise even for a singular
matrix, since its totalized inverse then vanishes on both sides. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder.Change
open LocalMetric LocalMetric.ShiftedSlice

theorem regular_smul {g : SecondOrder.MetricField} {x : E} (hg : RegularAt g x)
    {c : ℝ} (hc : 0 < c) : RegularAt (fun y => c • g y) x := by
  constructor
  · exact hg.positive.mono fun _ h => h.smul hc
  · intro i j
    exact contDiffAt_const.mul (hg.smooth i j)

theorem rough_smul_metric (g : SecondOrder.MetricField) (v : E → E) (x : E)
    {c : ℝ} (hc : 0 < c) : roughOne (fun y => c • g y) v x = c⁻¹ • roughOne g v x := by
  have inv : (c • g x)⁻¹ = c⁻¹ • (g x)⁻¹ := by
    by_cases h : IsUnit (g x).det
    · let := invertibleOfNonzero hc.ne'
      simpa only [invOf_eq_inv] using! Matrix.inv_smul (g x) c h
    · have hn : ¬ IsUnit (c • g x).det := by
        have hz : (g x).det = 0 := by simpa only [isUnit_iff_ne_zero,not_not] using h
        simp [hz]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hn,Matrix.nonsing_inv_apply_not_isUnit _ h,
        smul_zero]
  funext j
  simp only [roughOne,FibreScale.grad hc,nablaTensor,christoffel_scale g hc.ne',
    inv,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

end Ricci5.Kummer.Schauder.SecondOrder.Change

