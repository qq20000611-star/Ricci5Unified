import Ricci5.KummerA4Growth

/-! # A uniformly slow even scale and positive exterior infima -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

theorem scale_pos (z : ℝ) (a : 0 < r) (h : u.1 < p.T) : 0 < scale p z r u :=
  mul_pos a (add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr h))

theorem scale_event {d : Data p hz} (a : 0 < r) (b : (Pattern.pair z hz).atEvent c)
    (i : u ∈ p.strip) (j : p.ρ c u ≤ 2*d.r) :
    (r*d.m^2)*p.ρ c u ^ 2 ≤ scale p z r u ∧ scale p z r u ≤ r*p.ρ c u^2 := by
  rw [scale_eq z r i,mul_assoc,←mul_pow]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg d.near.gap.le (p.ρ_nn c _))
    ((d.near.both c b).gauge u i j) _) a.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (σ_nn _ _ _) (σ_le p b _) _) a.le⟩

theorem scale_exterior (p : Params) (z : ℝ) (a : 0 < r) {S : Set ℝ} (k : IsCompact S)
    (s : ∀ x ∈ S, q z x ≠ 0) :
    ∃ l : ℝ, 0 < l ∧ ∀ u ∈ p.strip, u.2 ∈ S → l ≤ scale p z r u := by
  by_cases d : S.Nonempty
  · obtain ⟨x,i,v⟩ := k.exists_isMinOn d
      (show Continuous (fun y => q z y^2) by unfold q; fun_prop).continuousOn
    refine ⟨_,mul_pos a (sq_pos_of_ne_zero (s x i)),fun u h j => ?_⟩
    exact mul_le_mul_of_nonneg_left ((v j).trans (le_add_of_nonneg_right
      (sub_nonneg.mpr h.2))) a.le
  exact ⟨1,zero_lt_one,fun _ _ i => (d ⟨_,i⟩).elim⟩

theorem q_square_lip (z x y : ℝ) : |q z x^2-q z y^2| ≤ 4*|x-y| := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith [q_bound z x,q_bound z y]))
    (q_lip z _ _) (abs_nonneg _) (by norm_num)

theorem scale_diff (p : Params) (z : ℝ) (a : 0 < r) (h : Close u v s) (k : s ≤ 1) :
    |scale p z r v - scale p z r u| ≤ r * (5*s) := by
  have i := (q_square_lip z v.2 u.2).trans (mul_le_mul_of_nonneg_left h.space (by norm_num))
  rw [scale,scale,←mul_sub,abs_mul,abs_of_pos a,
    show q z v.2^2+(p.T-v.1)-(q z u.2^2+(p.T-u.1)) =
      (q z v.2^2-q z u.2^2) - (v.1-u.1) by ring]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by nlinarith [h.time,h.nn])) a.le

theorem scale_compare (z : ℝ) (a : 0 < r) (b : 20*r ≤ 1)
    (s : 2*scale p z r u ≤ 1) (h : Close u v (2*scale p z r u)) :
    scale p z r u / 2 ≤ scale p z r v ∧ scale p z r v ≤ 2*scale p z r u := by
  have l : 0 ≤ scale p z r u := by linarith [h.nn]
  obtain ⟨i,j⟩ := abs_le.mp (scale_diff p z a h s)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right b l]

end Mirror

end Ricci5.Kummer.Terminal
