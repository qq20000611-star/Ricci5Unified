import Ricci5.KummerB3Shells

/-!
# Local and integrated weights in the TT projection

The parameter A may be any nonnegative number here. The terminal theorem
specializes it to a^p/L². All derivatives in the local algebra are multiplied
by s per space index and by s² for a time index.
-/
noncomputable section
open Real Set
namespace Ricci5.Kummer.Projection

structure Scales where
  a : ℝ
  L : ℝ
  ε : ℝ
  A : ℝ
  σ : ℝ
  pos : 0 < a
  slow : a ≤ L
  small : L ≤ 1
  reg : 0 ≤ ε
  amp : 0 ≤ A
  exp : 0 < σ

namespace Scales
variable (w : Scales) {s : ℝ}

theorem Lpos : 0 < w.L := w.pos.trans_le w.slow
theorem small_a : w.a ≤ 1 := w.slow.trans w.small
theorem spos (h : s ∈ Icc w.a 1) : 0 < s := w.pos.trans_le h.1

def δ := min 1 w.σ
def tail (s : ℝ) := (w.a/s)^w.δ
def R (s : ℝ) := w.ε*s^2
def W (s : ℝ) := w.A*(w.a/s)^w.σ
def H (s : ℝ) := w.R s + w.W s
def Z (s : ℝ) := w.a^2/s^4
def M (s : ℝ) := (s/w.L)*(w.a/s)^4
def N (s : ℝ) := (s/w.L)^2*(w.a/s)^4

/-- Weight for (7), including the two regular gauge perturbations. -/
def remainder (s : ℝ) := (w.H s)^2 + w.H s*w.M s + w.H s*w.N s
/-- Total integrand weight after elimination of the phase derivatives. -/
def cost (s : ℝ) :=
  (w.remainder s + w.R s + w.W s*(s/w.L) + w.W s*(s/w.L)^2) / s^2 * w.Z s

def regular := w.ε*w.a^2
def square := w.ε^2*w.a^2
def mixed := w.ε*w.A*w.a^2 + w.A^2
def first := w.ε*w.a^3/w.L + w.A*w.a/w.L
def second := w.ε*w.a^4/w.L^2 + w.A*w.a^2/w.L^2
def baseline := w.a^4/w.L^2
def core := w.mixed + w.first + w.second + w.baseline

/-- The right hand side of (2), with no hidden scale factors. -/
def rhs := budget w.a w.regular w.square w.core

theorem rhs_eq : w.rhs = w.ε*w.a^2*(1+|log w.a|) + w.ε^2*w.a^2 + w.ε*w.A*w.a^2 +
    w.A^2 + w.ε*w.a^3/w.L + w.A*w.a/w.L + w.ε*w.a^4/w.L^2 +
    w.A*w.a^2/w.L^2 + w.a^4/w.L^2 := by
  unfold rhs budget regular square core mixed first second baseline
  ring

theorem δ_pos : 0 < w.δ := lt_min zero_lt_one w.exp
theorem tail_pos (h : s ∈ Icc w.a 1) : 0 < w.tail s :=
  rpow_pos_of_pos (div_pos w.pos (w.spos h)) _
theorem ratio (h : s ∈ Icc w.a 1) : w.a/s ≤ 1 := (div_le_one (w.spos h)).mpr h.1
theorem ratio_tail (h : s ∈ Icc w.a 1) : w.a/s ≤ w.tail s := by
  have H := rpow_le_rpow_of_exponent_ge (div_pos w.pos (w.spos h)) (w.ratio h)
    (min_le_left (1:ℝ) w.σ)
  rwa [rpow_one] at H
theorem pow_tail (h : s ∈ Icc w.a 1) {k : ℕ} (hk : 1 ≤ k) :
    (w.a/s)^k ≤ w.tail s := by
  exact (pow_le_of_le_one (div_pos w.pos (w.spos h)).le (w.ratio h)
    (by omega : k≠0)).trans (w.ratio_tail h)
theorem tail_le_one (h : s ∈ Icc w.a 1) : w.tail s ≤ 1 :=
  rpow_le_one (div_pos w.pos (w.spos h)).le (w.ratio h) w.δ_pos.le
theorem W_tail (h : s ∈ Icc w.a 1) : w.W s ≤ w.A * w.tail s :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge (div_pos w.pos (w.spos h))
    (w.ratio h) (min_le_right (1:ℝ) w.σ)) w.amp
theorem W_le (h : s ∈ Icc w.a 1) : w.W s ≤ w.A :=
  (w.W_tail h).trans (mul_le_of_le_one_right w.amp (w.tail_le_one h))
theorem W_nn (h : s ∈ Icc w.a 1) : 0 ≤ w.W s :=
  mul_nonneg w.amp (rpow_pos_of_pos (div_pos w.pos (w.spos h)) _).le
theorem R_nn (s : ℝ) : 0 ≤ w.R s := mul_nonneg w.reg (sq_nonneg _)
theorem H_nn (h : s ∈ Icc w.a 1) : 0 ≤ w.H s := add_nonneg (w.R_nn _) (w.W_nn h)
theorem Z_nn (s : ℝ) : 0 ≤ w.Z s := by unfold Z; positivity
theorem M_nn (h : s ∈ Icc w.a 1) : 0 ≤ w.M s := by
  have := w.spos h
  have := w.Lpos
  unfold M; positivity
theorem N_nn (s : ℝ) : 0 ≤ w.N s := by unfold N; positivity
theorem M_sq (h : s ∈ Icc w.a 1) : (w.M s)^2 ≤ w.N s := by
  unfold M N
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity)
    (pow_le_one₀ (div_pos w.pos (w.spos h)).le (w.ratio h)) (by decide : (2:ℕ)≠0)) (sq_nonneg _)
theorem N_one (h : s ∈ Icc w.a 1) : w.N s ≤ 1 := by
  have := w.pos
  have := w.spos h
  have := w.Lpos
  rw [show w.N s = (w.a/w.L)^2 * (w.a/s)^2 by unfold N; field_simp]
  exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity) (w.ratio h))).trans
    (pow_le_one₀ (by positivity) ((div_le_one w.Lpos).mpr w.slow))
theorem M_one (h : s ∈ Icc w.a 1) : w.M s ≤ 1 := by
  nlinarith only [w.M_sq h,w.N_one h]
theorem remainder_nn (h : s ∈ Icc w.a 1) : 0 ≤ w.remainder s :=
  add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (w.H_nn h) (w.M_nn h)))
    (mul_nonneg (w.H_nn h) (w.N_nn _))
theorem cost_nn (h : s ∈ Icc w.a 1) : 0 ≤ w.cost s := by
  have := w.remainder_nn h
  have := w.R_nn s
  have := w.W_nn h
  have := w.Z_nn s
  have := w.Lpos
  have := w.spos h
  unfold cost; positivity

theorem terms_nn : 0 ≤ w.regular ∧ 0 ≤ w.square ∧ 0 ≤ w.core := by
  have := w.reg
  have := w.amp
  have := w.pos
  have := w.Lpos
  unfold regular square core mixed first second baseline
  exact ⟨by positivity,by positivity,by positivity⟩
theorem baseline_nn : 0 ≤ w.baseline := by unfold baseline; positivity
theorem baseline_le : w.baseline ≤ w.rhs := by
  have := w.reg
  have := w.amp
  have := w.pos
  have := w.Lpos
  unfold rhs budget regular square core mixed first second
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_left (by positivity))
theorem rhs_nn : 0 ≤ w.rhs := w.baseline_nn.trans w.baseline_le

end Scales
end Ricci5.Kummer.Projection
