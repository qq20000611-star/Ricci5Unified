import Ricci5.KummerRoughTorus
import Ricci5.FibreRoughLimitZero

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The physical dual norm for a positive multiple of the Euclidean
metric controls each of the four real components. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.FlatCone
open Hopf LocalMetric LocalMetric.ShiftedSlice

theorem flat_pos {c : ℝ} (hc : 0<c) (x : Source) : (flatMetric c x).PosDef :=
  (Matrix.PosDef.one).smul hc

theorem flat_dual {c : ℝ} (hc : 0<c) (x b : Source) :
    Dilation.dualLength (flatMetric c x) b = Real.sqrt (c⁻¹ * mass b) := by
  rw [Dilation.dualLength,flat_inverse hc,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_smul,smul_eq_mul]
  simp only [mass,dotProduct,Fin.sum_univ_four,pow_two]

theorem norm_le_mass (b : Source) : ‖b‖ ≤ Real.sqrt (mass b) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have H := Finset.single_le_sum (f:=fun j => b j^2) (fun j _ => sq_nonneg (b j)) (Finset.mem_univ i)
  simpa only [mass,Fin.sum_univ_four] using! H

theorem norm_le_dual {c : ℝ} (hc : 0<c) (x b : Source) :
    ‖b‖ ≤ Real.sqrt c * Dilation.dualLength (flatMetric c x) b := by
  rw [flat_dual hc,← Real.sqrt_mul hc.le,mul_inv_cancel_left₀ hc.ne']
  exact norm_le_mass b

theorem norm_decay {c M ν : ℝ} (hc : 0<c) {x : Source} (hx : x≠0) {b : Source}
    (bound : mass x ^ (ν/2) * Dilation.dualLength (flatMetric c x) b ≤ M) :
    ‖b‖ ≤ (Real.sqrt c * M) * mass x ^ ((-ν)/2) := by
  have le := (le_div_iff₀ (Real.rpow_pos_of_pos (mass_pos hx) (ν/2))).mpr
    ((mul_comm _ _).le.trans bound)
  rw [neg_div,Real.rpow_neg (mass_pos hx).le,mul_assoc,← div_eq_mul_inv]
  exact (norm_le_dual hc x b).trans (mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg _))

end Ricci5.Kummer.FlatCone
