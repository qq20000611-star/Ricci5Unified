import Ricci5.KummerA5Split

/-! # Absolute terminal coefficients through k, including the endpoint exponent β -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def event (p : Params) (c : ℝ) : Point := (p.T,c)
def coeff (p : Params) (c : ℝ) (f : Fn) (j : ℕ) := flow p f j (event p c)

theorem last_exponent (p : Params) : exponent p p.k = p.β := by
  unfold exponent Params.w; ring

variable {p : Params} {c ε M : ℝ} {f : Fn} {u : Point} {j N : ℕ}

theorem flow_split (p : Params) (f : Fn)
    (s : Summable (fun i => wave p f (scale p.base i) j u)) (n : ℕ) :
    flow p f j u = pastSum p f n j u + ∑' i, wave p f (scale (scale p.base n) i) j u := by
  have a := (s.sum_add_tsum_nat_add n).symm
  simpa only [Nat.add_comm _ n,scale_add p.base n] using! a

namespace Input₁
variable (a : Input₁ p c ε f M)
include a

theorem terminal_sum (l : j ≤ p.k) :
    Summable (fun i => wave p f (scale p.base i) j (event p c)) ∧
    |coeff p c f j| ≤ expense p c ε * M *
      (geom (exponent p j) * p.base^exponent p j) :=
  geo_paid p.base_pos (exponent_low l) (mul_nonneg (expense_pos _ _ _).le a.nn)
    (fun i => a.at_scale (scale_pos p.base_pos i) (scale_le p.base_pos _)
      (Box.event _ _ (scale_pos p.base_pos i).le) (by omega))

theorem coeff_gap (l : j ≤ p.k) (n : ℕ) :
    |coeff p c f j - pastSum p f n j (event p c)| ≤ expense p c ε * M *
      (geom (exponent p j) * (scale p.base n)^exponent p j) := by
  rw [coeff,flow_split p f (a.terminal_sum l).1 n,add_sub_cancel_left]
  have d := scale_pos p.base_pos n
  exact (geo_paid d (exponent_low l) (mul_nonneg (expense_pos _ _ _).le a.nn)
    (fun i => a.at_scale (scale_pos d i) ((scale_le d i).trans (scale_le p.base_pos n))
      (Box.event _ _ (scale_pos d i).le) (by omega))).2

theorem past_high (n : ℕ) (h : Box p c (scale p.base n) u) (l : p.k < j) (q : j ≤ p.k+2) :
    |pastSum p f n j u| ≤ expense p c ε * M *
      (geom (-(exponent p j)) * (scale p.base n)^exponent p j) :=
  coarse_paid p.base_pos (exponent_high l) (mul_nonneg (expense_pos _ _ _).le a.nn) n
    (fun i g => a.at_scale (scale_pos p.base_pos i) (scale_le p.base_pos _)
      (h.inc (scale_lt p.base_pos g).le) q)
end Input₁

end Ricci5.Kummer.Terminal
