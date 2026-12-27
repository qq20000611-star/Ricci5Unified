import Ricci5.KummerAreaVectorChange

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Raising a covector commutes with a change of frame when the metric
and covector on each side have the same local normalization. The
nondegeneracy of the source metric forces the frame to be invertible. -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Change

theorem raised_scaled_pair {g G J : Square} {w v : E} {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hu : IsUnit g.det)
    (metric : a • g = Jᵀ * (d • G) * J) (form : a • w = Jᵀ *ᵥ (d • v)) :
    J *ᵥ (g⁻¹ *ᵥ w) = G⁻¹ *ᵥ v := by
  have hJ : IsUnit J.det := by
    have h : IsUnit (a • g).det := by
      rw [Matrix.det_smul]
      exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha.ne')).mul hu
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply h.ne_zero
    rw [metric,Matrix.det_mul,hz,mul_zero]
  rw [Matrix.mul_smul,Matrix.smul_mul] at metric
  rw [Matrix.mulVec_smul] at form
  refine raised_pullback (mul_pos (inv_pos.mpr ha) hd) hJ ?_ ?_
  · rw [mul_smul,← metric,inv_smul_smul₀ ha.ne']
  · rw [mul_smul,← form,inv_smul_smul₀ ha.ne']

end Ricci5.Kummer.RealGeometry
