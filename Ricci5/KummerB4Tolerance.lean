import Ricci5.KummerB4TensorSource
import Ricci5.KummerB4Threshold

/-! # A common smallness threshold before choosing a path or a perturbation -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {K c ε : ℝ}

def tolerance (c K : ℝ) := min 1 (c/4/(1+|K|))

theorem tolerance_pos (p : 0 < c) (K : ℝ) : 0 < tolerance c K :=
  lt_min one_pos (by positivity)

theorem tolerance_one (c K : ℝ) : tolerance c K ≤ 1 := min_le_left _ _

theorem tolerance_bound (n : 0 ≤ ε) (e : ε ≤ tolerance c K) : K * ε ≤ c/4 := by
  have h := (le_div_iff₀ (by positivity : 0 < 1+|K|)).mp (e.trans (min_le_right _ _))
  rw [mul_comm] at h
  exact (mul_le_mul_of_nonneg_right
    ((le_abs_self K).trans (le_add_of_nonneg_left zero_le_one)) n).trans h

theorem tolerance_sum {E : Type*} [NormedAddCommGroup E] {x y : E} {d e : ℝ}
    (n : 0 ≤ d) (m : 0 ≤ e) (s : d ≤ tolerance c K) (t : e ≤ tolerance c K)
    (u : ‖x‖ ≤ K*d) (v : ‖y‖ ≤ K*e) :
    ‖x‖ ≤ c/2 ∧ ‖x+y‖ ≤ c/2 := by
  have l := u.trans (tolerance_bound n s)
  have r := v.trans (tolerance_bound m t)
  exact ⟨l.trans (by linarith [norm_nonneg x]),
    (norm_add_le x y).trans ((add_le_add l r).trans_eq (by ring))⟩

end Ricci5.Kummer.Residual
