import Ricci5.KummerA6Partition

/-! # Uniqueness from small errors and compatibility with addition -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Sewing
variable {E : Type*} [NormedAddCommGroup E] {a b x y z q C D : ℝ}
  {A B : ℝ → ℝ → E}

theorem sums_diff (d : ℝ → E) (n : ℕ) (x y : ℝ) :
    sums (fun u v => d v - d u) n x y = d y - d x := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [sums,ih]; abel

theorem sums_add (A B : ℝ → ℝ → E) (n : ℕ) (x y : ℝ) :
    sums (fun u v => A u v + B u v) n x y = sums A n x y + sums B n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [sums,ih]; abel

theorem identify {d : ℝ → E} (hq : 1 < q) (k : Sub a b x y)
    (v : ∀ ⦃s t⦄, Sub a b s t → dist (A s t) (d t - d s) ≤ D*(t-s)^q) :
    Tendsto (fun n => sums A n x y) atTop (𝓝 (d y - d x)) := by
  have w := (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_pos q).le (ratio_lt hq)).const_mul
    (D*(y-x)^q)
  rw [mul_zero] at w
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
    simpa only [sums_diff] using estimate (B := fun u v => d v - d u) n v k) w

theorem Control.recognize [CompleteSpace E] {p : ℝ} {d : ℝ → E} (h : Control A a b C q)
    (hp : 1 < p) (k : Sub a b x y)
    (v : ∀ ⦃s t⦄, Sub a b s t → dist (A s t) (d t - d s) ≤ D*(t-s)^p) :
    value A x y = d y - d x :=
  tendsto_nhds_unique (h.limit k) (identify hp k v)

end Sewing

end Ricci5.A6
