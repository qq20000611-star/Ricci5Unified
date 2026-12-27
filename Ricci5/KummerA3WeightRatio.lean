import Ricci5.KummerA3Segment

/-! # The exact weight comparison in moving coordinates -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
namespace Scales
variable {D : ℕ → Type*} {s : Scales D} {n : ℕ} {u v : D n} {r t w k : ℝ}

theorem A_pos (s : Scales D) (n : ℕ) (u : D n) : 0 < s.A n u := by
  have ha := s.pos n u
  have hl := (s.radii n u).2.2.2
  unfold A
  positivity

theorem base_weight (s : Scales D) (n : ℕ) (u : D n) : s.ω n u 0 = s.A n u := by
  simp only [ω,add_zero,div_self (s.pos n u).ne',Real.one_rpow,mul_one]

theorem weight_ratio (hr : 0 ≤ r) (ht : 0 ≤ t) :
    s.ω n v t / s.ω n u r =
    s.A n v / s.A n u *
      ((s.a n v / s.a n u) / ((s.a n v + t) / (s.a n u + r)))^s.σ := by
  have hu := s.pos n u
  have hv := s.pos n v
  have h : (s.a n v / s.a n u) / ((s.a n v + t) / (s.a n u + r)) =
      (s.a n v / (s.a n v + t)) / (s.a n u / (s.a n u + r)) := by
        simp only [div_div_eq_mul_div]
        ring
  rw [h,Real.div_rpow (by positivity) (by positivity)]
  unfold ω
  ring

def weightCost (s : Scales D) (k : ℝ) := 2 * (2*k)^s.σ

theorem weightCost_nn (s : Scales D) (hk : 0 ≤ k) : 0 ≤ s.weightCost k := by
  unfold weightCost
  positivity

theorem weight_le (hr : 0 ≤ r) (ht : 0 ≤ t) (hw : 0 < w) (hk : 0 ≤ k)
    (ha : s.a n v / s.a n u ≤ 2) (hA : s.A n v / s.A n u ≤ 2)
    (scale : w * (s.a n u + r) ≤ k * (s.a n v + t)) :
    s.ω n v t / s.ω n u r ≤ s.weightCost k * w ^ (-s.σ) := by
  have hu := add_pos_of_pos_of_nonneg (s.pos n u) hr
  have hv := add_pos_of_pos_of_nonneg (s.pos n v) ht
  have h := div_pos (s.pos n v) (s.pos n u)
  have frac :
      (s.a n v / s.a n u) / ((s.a n v + t) / (s.a n u + r)) ≤ 2*k/w := by
    rw [div_div_eq_mul_div, div_le_div_iff₀ hv hw, mul_right_comm, mul_assoc, mul_assoc]
    exact mul_le_mul ha scale (by positivity) (by norm_num)
  rw [weight_ratio hr ht,weightCost,Real.rpow_neg hw.le,mul_assoc,←div_eq_mul_inv,
    ← Real.div_rpow (by positivity) hw.le]
  exact mul_le_mul hA (Real.rpow_le_rpow (by positivity) frac s.range.1.le)
    (by positivity) (by norm_num)

end Scales

end Ricci5.Kummer.MovingCap
