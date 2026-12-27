import Ricci5.KummerB2DualBound

/-! # Comparison of all real radius powers, including negative ones -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

theorem powers_le {s t K : ℝ} (hs : 0<s) (ht : 0<t) (hk : 1≤K)
    (a : s ≤ K*t) (b : t ≤ K*s) (δ : ℝ) :
    s^δ ≤ K^|δ| * t^δ := by
  have c := zero_lt_one.trans_le hk
  rcases le_total 0 δ with d|d
  · rw [abs_of_nonneg d,← Real.mul_rpow c.le ht.le]
    exact Real.rpow_le_rpow hs.le a d
  have m : s⁻¹ ≤ K*t⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ ht,inv_mul_le_iff₀ hs,mul_comm]
    exact b
  rw [abs_of_nonpos d,show s^δ=(s⁻¹)^(-δ) by rw [Real.inv_rpow hs.le,Real.rpow_neg hs.le,inv_inv],
    show t^δ=(t⁻¹)^(-δ) by rw [Real.inv_rpow ht.le,Real.rpow_neg ht.le,inv_inv]]
  rw [← Real.mul_rpow c.le (inv_nonneg.mpr ht.le)]
  exact Real.rpow_le_rpow (inv_nonneg.mpr hs.le) m (neg_nonneg.mpr d)

end Ricci5.Kummer.AxialGauge
