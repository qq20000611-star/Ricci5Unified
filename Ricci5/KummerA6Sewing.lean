import Ricci5.KummerA6Dyadic

/-! # The limit and its quantitative approximation by left sums -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Sewing
variable {E : Type*} [NormedAddCommGroup E] {a b x y z q C D : ℝ}
  {A B : ℝ → ℝ → E}

variable [CompleteSpace E]

def value (A : ℝ → ℝ → E) (x y : ℝ) := limUnder atTop (fun n => sums A n x y)

theorem Control.limit (h : Control A a b C q) (k : Sub a b x y) :
    Tendsto (fun n => sums A n x y) atTop (𝓝 (value A x y)) := by
  apply tendsto_nhds_limUnder
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _
    (ratio_lt h.pos) (h.step k))

theorem Control.error (h : Control A a b C q) (k : Sub a b x y) (n : ℕ) :
    dist (sums A n x y) (value A x y) ≤ C*(y-x)^q * ratio q^n/(1-ratio q) :=
  dist_le_of_le_geometric_of_tendsto _ _ (ratio_lt h.pos) (h.step k) (h.limit k) n

theorem Control.first (h : Control A a b C q) (k : Sub a b x y) :
    dist (A x y) (value A x y) ≤ C*(y-x)^q/(1-ratio q) := by
  simpa only [pow_zero,mul_one,sums] using h.error k 0

theorem Control.midpoint (h : Control A a b C q) (k : Sub a b x y) :
    value A x y = value A x (mid x y) + value A (mid x y) y :=
  tendsto_nhds_unique ((h.limit k).comp (tendsto_add_atTop_nat 1))
    ((h.limit k.leading).add (h.limit k.trailing))

theorem Control.diagonal (h : Control A a b C q) (k : x ∈ Icc a b) :
    value A x x = 0 := by
  have m := h.midpoint (show Sub a b x x from ⟨k.1,le_rfl,k.2⟩)
  rw [show mid x x = x by unfold mid; ring] at m
  exact (add_left_cancel (m.symm.trans (add_zero _).symm))

theorem small (h : 1 < q) (C x y : ℝ) :
    Tendsto (fun n : ℕ => C*(y-x)^q * ratio q^n/(1-ratio q)) atTop (𝓝 0) := by
  have v := tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_pos q).le (ratio_lt h)
  simpa only [mul_zero,zero_div] using ((v.const_mul (C*(y-x)^q)).div_const (1-ratio q))

theorem Control.unif (h : Control A a b C q) (k : Sub a b x y) (n : ℕ) :
    dist (sums A n x y) (value A x y) ≤ C*(b-a)^q * ratio q^n/(1-ratio q) := by
  apply (h.error k n).trans
  have := h.nn
  have := (ratio_pos q).le
  have := sub_pos.mpr (ratio_lt h.pos)
  have := sub_nonneg.mpr k.order
  have : 0 ≤ q := zero_le_one.trans h.pos.le
  gcongr
  · exact k.right
  · exact k.left

theorem Control.compare (h : Control A a b C q) (k : Sub a b x y)
    (v : ∀ ⦃s t⦄, Sub a b s t → dist (A s t) (B s t) ≤ D*(t-s)^q) :
    Tendsto (fun n => sums B n x y) atTop (𝓝 (value A x y)) := by
  have w := tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_pos q).le (ratio_lt h.pos)
  have t := w.const_mul (D*(y-x)^q)
  rw [mul_zero] at t
  rw [tendsto_iff_dist_tendsto_zero]
  have l := tendsto_iff_dist_tendsto_zero.mp (h.limit k)
  have u := t.add l
  rw [zero_add] at u
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) u
  exact (dist_triangle _ (sums A n x y) _).trans
    (add_le_add ((dist_comm _ _).trans_le (estimate n v k)) le_rfl)

end Sewing

end Ricci5.A6
