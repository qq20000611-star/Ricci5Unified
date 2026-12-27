import Ricci5.KummerSchauderKernel

/-! Transport of a two-point Hölder bound by a Lipschitz change of
coordinates and a Lipschitz family of linear functionals. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open Schauder

theorem transport_pair {s h α H B r : ℝ} {L R : E →L[ℝ] ℝ} {a b x z : E}
    (hs : 0 < s) (hh : 0 < h) (ha : 0 < α) (hb : α < 1)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hr : 0 ≤ r) (hrh : r ≤ h)
    (ln : ‖L‖ ≤ H) (ld : h * ‖L-R‖ ≤ H*r)
    (coord : h * ‖x-z‖ ≤ H*s*r) (bn : ‖b‖ ≤ B)
    (osc : s^α * ‖a-b‖ ≤ B * ‖x-z‖^α) :
    h^α * |L a - R b| ≤ (H*H^α+H)*B*r^α := by
  have hn := Real.rpow_nonneg hh.le α
  have changeVec : h^α * ‖a-b‖ ≤ H^α * B * r^α := by
    have move := Real.rpow_le_rpow (mul_nonneg hh.le (norm_nonneg _)) coord ha.le
    rw [Real.mul_rpow hh.le (norm_nonneg _),Real.mul_rpow (mul_nonneg hH hs.le) hr,
      Real.mul_rpow hH hs.le] at move
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hs α)).mp
    calc
      _ = h^α * (s^α * ‖a-b‖) := by ring
      _ ≤ h^α * (B * ‖x-z‖^α) := mul_le_mul_of_nonneg_left osc hn
      _ = B * (h^α * ‖x-z‖^α) := by ring
      _ ≤ B * (H^α * s^α * r^α) := mul_le_mul_of_nonneg_left move hB
      _ = _ := by ring
  have changeMap : h^α * ‖L-R‖ ≤ H * r^α := by
    have he := sub_nonneg.mpr hb.le
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hh (1-α))).mp
    rw [← mul_assoc,← Real.rpow_add hh,sub_add_cancel,Real.rpow_one]
    calc
      _ ≤ H*r := ld
      _ = H * (r^(1-α) * r^α) := by
        rw [← Real.rpow_add_of_nonneg hr he ha.le,sub_add_cancel,Real.rpow_one]
      _ ≤ H * (h^(1-α) * r^α) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr hrh he) (Real.rpow_nonneg hr α)) hH
      _ = _ := by ring
  have split : |L a - R b| ≤ H * ‖a-b‖ + ‖L-R‖ * B := by
    have eq : L a - R b = L (a-b) + (L-R) b := by
      rw [map_sub,sub_apply]
      ring
    rw [eq,← Real.norm_eq_abs]
    exact (norm_add_le _ _).trans (add_le_add
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right ln (norm_nonneg _)))
      (((L-R).le_opNorm _).trans (mul_le_mul_of_nonneg_left bn (norm_nonneg _))))
  calc
    _ ≤ h^α * (H * ‖a-b‖ + ‖L-R‖ * B) := mul_le_mul_of_nonneg_left split hn
    _ = H * (h^α * ‖a-b‖) + (h^α * ‖L-R‖) * B := by ring
    _ ≤ H * (H^α * B * r^α) + (H * r^α) * B :=
      add_le_add (mul_le_mul_of_nonneg_left changeVec hH) (mul_le_mul_of_nonneg_right changeMap hB)
    _ = _ := by ring

end Ricci5.Kummer.RealGeometry
