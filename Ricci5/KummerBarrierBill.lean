import Ricci5.KummerB4PowerSigns

/-! # Exact comparison of the B4 Ricci-square source with the radius barrier -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.Barrier

open Ricci5.Kummer.Residual
variable {K C t a b r u v : ℝ} {d : Scale}

theorem price (d : Scale) : d.s * d.source^2 ≤ d.gain := by shell_power d

theorem bounded (d : Scale) : d.s * (1+d.source)^2 ≤ 4 := by
  calc
    _ ≤ d.s * (2+2*d.source^2) := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (1-d.source)]) d.s0.le
    _ ≤ 4 := by linarith [d.unit,(price d).trans d.slow]

theorem pay (e : |r| ≤ C*(1+d.source)) : d.s*(2*r^2) ≤ 8*C^2 := by
  have v := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,mul_pow] at v
  linarith only [mul_le_mul_of_nonneg_left v d.s0.le,
    mul_le_mul_of_nonneg_left (bounded d) (sq_nonneg C)]

theorem dominate (e : |r| ≤ C*(1+d.source)) (p : 0 < u) (q : u ≤ d.s)
    (o : v ≤ -(1/(8*u))) : 2*r^2 + 64*C^2*v ≤ 0 := by
  have w := (mul_le_mul_of_nonneg_right q (show 0 ≤ 2*r^2 by positivity)).trans (pay e)
  have j := mul_le_mul_of_nonneg_left o (show 0 ≤ 64*C^2 by positivity)
  refine le_trans (add_le_add le_rfl j) ?_
  field_simp
  linarith only [w]

theorem drift_cost (e : |r| ≤ C*(1+d.source)) (p : 0 < u) (q : u ≤ d.s)
    (m : 1/(4*u) ≤ K) (o : v ≤ 1/(8*u)) :
    2*r^2 + 64*C^2*(v-K) ≤ 0 := by
  apply dominate e p q
  linarith [show 1/(4*u) = 2*(1/(8*u)) by ring]

end Ricci5.Barrier
