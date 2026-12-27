import Ricci5.KummerAnnularProfiles

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The relative scale may vary throughout a fixed closed interval.
On the normalized cone it suffices to make the product of the two
annular parameters small to retain positive density. -/
open Metric
namespace Ricci5.Kummer.RealGeometry

theorem relative_density :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {t s b w : ℝ}, 0 ≤ t → 0 ≤ s → t*s ≤ ε →
      b ∈ closedBall (1:ℝ) (1/2) → (1:ℝ)/16 ≤ w →
      0 < Annular.densityN (t*b^4) s w := by
  obtain ⟨M, hm, slope⟩ := Radial.exists_derivative_bound
  have pos : 0 < 1+128*M := by positivity
  refine ⟨1/(1+128*M), one_div_pos.mpr pos, ?_⟩
  intro t s b w ht hs small hb hw
  rw [mem_closedBall, Real.dist_eq, abs_le] at hb
  have hp : 0 < 2*w := by linarith only [hw]
  have b4 : b^4 ≤ (2:ℝ)^4 :=
    pow_le_pow_left₀ (by linarith only [hb.1]) (by linarith only [hb.2]) _
  have ratio : b^4/(2*w) ≤ 128 := (div_le_iff₀ hp).mpr (by linarith only [b4, hw])
  have bound : |t*b^4*Annular.densitySlope s w| < 1 := by
    calc
      _ = t*s*(b^4/(2*w)*|deriv Radial.cutoff (s*w)|) := by
        rw [Annular.densitySlope, ← mul_assoc, abs_mul,
          abs_of_nonneg (mul_nonneg (mul_nonneg ht (by positivity)) (div_nonneg hs hp.le))]
        ring
      _ ≤ t*s*(128*M) := mul_le_mul_of_nonneg_left
        (mul_le_mul ratio (slope _) (abs_nonneg _) (by norm_num)) (mul_nonneg ht hs)
      _ ≤ 1/(1+128*M)*(128*M) := mul_le_mul_of_nonneg_right small (by positivity)
      _ < 1 := by
        rw [div_mul_eq_mul_div]
        exact (div_lt_one pos).mpr (by linarith)
  rw [Annular.densityN]
  linarith only [(abs_lt.mp bound).1]

end Ricci5.Kummer.RealGeometry
