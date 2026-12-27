import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Interpolate a uniform error bound and a Lipschitz bound with a
common coefficient. Nonnegative powers allow either scale to vanish. -/
namespace Ricci5.Kummer.RealGeometry

theorem slope_interpolation {r x e K α : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x)
    (he : 0 ≤ e) (hk : 0 ≤ K) (ha : 0 < α) (hb : α < 1)
    (v : e ≤ K*r) (l : e ≤ K*x) : e ≤ K*r^(1-α)*x^α := by
  have h : 0 ≤ 1-α := sub_nonneg.mpr hb.le
  have split (a : ℝ) (h₀ : 0 ≤ a) : a^(1-α) * a^α = a := by
    rw [← Real.rpow_add_of_nonneg h₀ h ha.le,sub_add_cancel,Real.rpow_one]
  calc
    e = e^(1-α) * e^α := (split e he).symm
    _ ≤ (K*r)^(1-α) * (K*x)^α :=
      mul_le_mul (Real.rpow_le_rpow he v h) (Real.rpow_le_rpow he l ha.le)
        (Real.rpow_nonneg he _) (Real.rpow_nonneg (mul_nonneg hk hr) _)
    _ = K*r^(1-α)*x^α := by
      rw [Real.mul_rpow hk hr,Real.mul_rpow hk hx,mul_mul_mul_comm,split K hk,mul_assoc]

end Ricci5.Kummer.RealGeometry

