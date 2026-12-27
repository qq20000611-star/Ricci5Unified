import Ricci5.KummerSchauderKernel

/-! Rescaling a small displacement preserves the patch radius and
gives the required Lipschitz bound at the new scale. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open Schauder

theorem shift_bound {a D h s H θ r : ℝ} {d : E} (ha : 0 < a) (hh : 0 < h)
    (hd : 0 < D) (hot : D*θ ≤ s) (cost : D ≤ H*s) (close : r < θ*h)
    (bound : h*‖d‖ ≤ D*a*r) :
    ‖a⁻¹ • d‖ ≤ s ∧ h*‖a⁻¹ • d‖ ≤ H*s*r := by
  have scaled : h*‖a⁻¹ • d‖ ≤ D*r := by
    calc
      _ = a⁻¹ * (h*‖d‖) := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),mul_left_comm]
      _ ≤ a⁻¹ * (D*a*r) := mul_le_mul_of_nonneg_left bound (inv_pos.mpr ha).le
      _ = D*r := by rw [mul_comm D a,mul_assoc a D r,inv_mul_cancel_left₀ ha.ne']
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right
    ((mul_nonneg hh.le (norm_nonneg _)).trans scaled) hd
  refine ⟨(mul_le_mul_iff_right₀ hh).mp ?_,scaled.trans (mul_le_mul_of_nonneg_right cost hr)⟩
  calc
    _ ≤ D*r := scaled
    _ ≤ D*(θ*h) := mul_le_mul_of_nonneg_left close.le hd.le
    _ = h*(D*θ) := by rw [← mul_assoc,mul_comm _ h]
    _ ≤ h*s := mul_le_mul_of_nonneg_left hot hh.le

end Ricci5.Kummer.RealGeometry
