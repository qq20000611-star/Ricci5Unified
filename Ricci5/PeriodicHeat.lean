import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Finite Fourier heat evolution on the circle with terminal time zero.
The index `j` records actual spatial derivatives. Taking a time derivative
increments that index by two. The shift operator multiplies the terminal
profile by `cos z - c` using only neighbouring integer frequencies. -/

noncomputable section
open scoped ContDiff
namespace Ricci5.CircleHeat

/-- The terminal profile at level `n` is `(cos z - c)^n cos(kz)`. -/
def shiftPower (c : ℝ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f, k => f k
  | n+1, f, k =>
      (shiftPower c n f (k+1) + shiftPower c n f (k-1))/2 - c*shiftPower c n f k

/-- At level `n` only integer frequencies in `[k-n,k+n]` are used. -/
theorem shiftPower_local (c : ℝ) (n : ℕ) (k : ℤ) {f h : ℤ → ℝ}
    (same : ∀ l : ℤ, k-(n:ℤ) ≤ l → l ≤ k+(n:ℤ) → f l = h l) :
    shiftPower c n f k = shiftPower c n h k := by
  induction n generalizing k with
  | zero => exact same k (by simp) (by simp)
  | succ n ih =>
    simp only [shiftPower]
    have h₁ := ih (k+1) (fun l hl hu => same l (by omega) (by omega))
    have h₂ := ih (k-1) (fun l hl hu => same l (by omega) (by omega))
    have h₃ := ih k (fun l hl hu => same l (by omega) (by omega))
    rw [h₁, h₂, h₃]

private def mode (j : ℕ) (s z : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-((k:ℝ)^2)*s) * (k:ℝ)^j * Real.cos ((k:ℝ)*z + (j:ℝ)*(Real.pi/2))

/-- The cosine heat solution and all its spatial jets, including before its
prescribed terminal time `s = 0`. Each Fourier mode has a nonzero heat multiplier. -/
def jet (c : ℝ) (n : ℕ) (k : ℤ) (j : ℕ) (s z : ℝ) : ℝ :=
  shiftPower c n (mode j s z) k

theorem jet_smooth (c : ℝ) (n : ℕ) (k : ℤ) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => jet c n k j p.1 p.2) := by
  induction n generalizing k with
  | zero => unfold jet shiftPower mode; fun_prop
  | succ n ih =>
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      (jet c n (k+1) j p.1 p.2 + jet c n (k-1) j p.1 p.2)/2 - c*jet c n k j p.1 p.2)
    apply ContDiff.sub
    · exact ((ih (k+1)).add (ih (k-1))).div_const 2
    · exact contDiff_const.mul (ih k)

private theorem mode_space (j : ℕ) (s z : ℝ) (k : ℤ) :
    HasDerivAt (fun y => mode j s y k) (mode (j+1) s z k) z := by
  have hd := ((((hasDerivAt_id z).const_mul (k:ℝ)).add_const ((j:ℝ)*(Real.pi/2))).cos).const_mul
    (Real.exp (-((k:ℝ)^2)*s)*(k:ℝ)^j)
  convert hd using 1 <;> first | rfl | skip
  all_goals unfold mode
  simp only [id_eq]
  rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi_div_two, pow_succ]
  ring

private theorem mode_time (j : ℕ) (s z : ℝ) (k : ℤ) :
    HasDerivAt (fun u => mode j u z k) (mode (j+2) s z k) s := by
  have hd := ((((hasDerivAt_id s).const_mul (-((k:ℝ)^2))).exp).mul_const ((k:ℝ)^j)).mul_const
    (Real.cos ((k:ℝ)*z+(j:ℝ)*(Real.pi/2)))
  convert hd using 1 <;> first | rfl | skip
  all_goals unfold mode
  simp only [id_eq]
  rw [Nat.cast_add, Nat.cast_ofNat, add_mul, show (2:ℝ)*(Real.pi/2) = Real.pi by ring,
    ← add_assoc, Real.cos_add_pi, pow_add]
  ring

theorem jet_space (c : ℝ) (n : ℕ) (k : ℤ) (j : ℕ) (s z : ℝ) :
    HasDerivAt (fun y => jet c n k j s y) (jet c n k (j+1) s z) z := by
  induction n generalizing k with
  | zero => exact mode_space j s z k
  | succ n ih => exact (((ih (k+1)).add (ih (k-1))).div_const 2).sub ((ih k).const_mul c)

theorem jet_time (c : ℝ) (n : ℕ) (k : ℤ) (j : ℕ) (s z : ℝ) :
    HasDerivAt (fun u => jet c n k j u z) (jet c n k (j+2) s z) s := by
  induction n generalizing k with
  | zero => exact mode_time j s z k
  | succ n ih => exact (((ih (k+1)).add (ih (k-1))).div_const 2).sub ((ih k).const_mul c)

theorem space_iterate (c : ℝ) (n : ℕ) (k : ℤ) (j b : ℕ) (s : ℝ) :
    iteratedDeriv b (jet c n k j s) = jet c n k (j+b) s := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun z => (jet_space c n k (j+b) s z).deriv

theorem time_iterate (c : ℝ) (n : ℕ) (k : ℤ) (j b : ℕ) (z : ℝ) :
    iteratedDeriv b (fun s => jet c n k j s z) = fun s => jet c n k (j+2*b) s z := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [iteratedDeriv_succ, ih]
    ext s
    rw [show j+2*(b+1) = (j+2*b)+2 by omega]
    exact (jet_time c n k (j+2*b) s z).deriv

theorem heat_equation (c : ℝ) (n : ℕ) (k : ℤ) (s z : ℝ) :
    deriv (fun u => jet c n k 0 u z) s = iteratedDeriv 2 (jet c n k 0 s) z := by
  rw [(jet_time c n k 0 s z).deriv, space_iterate]

theorem terminal (c : ℝ) (n : ℕ) (k : ℤ) (z : ℝ) :
    jet c n k 0 0 z = (Real.cos z-c)^n * Real.cos ((k:ℝ)*z) := by
  induction n generalizing k with
  | zero => simp [jet, shiftPower, mode]
  | succ n ih =>
    change (jet c n (k+1) 0 0 z + jet c n (k-1) 0 0 z)/2 - c*jet c n k 0 0 z = _
    rw [ih, ih, ih, Int.cast_add, Int.cast_sub, Int.cast_one,
      add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub, pow_succ]
    ring

theorem even (c : ℝ) (n : ℕ) (k : ℤ) (s z : ℝ) :
    jet c n k 0 s (-z) = jet c n k 0 s z := by
  apply shiftPower_local
  intro l _ _
  simp [mode]

theorem periodic (c : ℝ) (n : ℕ) (k : ℤ) (s : ℝ) :
    Function.Periodic (jet c n k 0 s) (2*Real.pi) := by
  intro z
  apply shiftPower_local
  intro l _ _
  simp [mode, mul_add, Real.cos_add_int_mul_two_pi]

end Ricci5.CircleHeat
