import Ricci5.KummerA5Span
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # The interpolation diagonal at a single center and at each reflected center -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

/-- Product version of the triangular differentiation argument in MirrorJets. -/
theorem power_diagonal {q f : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : q a = 0) (n j : ℕ) (hj : j ≤ n) :
    iteratedDeriv j (fun x => q x ^ n * f x) a =
      if j = n then n.factorial * (deriv q a)^n * f a else 0 := by
  induction n generalizing j f with
  | zero =>
    have := Nat.eq_zero_of_le_zero hj
    subst j
    simp
  | succ n ih =>
    cases j with
    | zero => simp [ha]
    | succ j =>
      let b := fun x => ((n:ℝ)+1)*deriv q x*f x + q x*deriv f x
      have hq' : ContDiff ℝ ∞ (deriv q) := hq.deriv'
      have hf' : ContDiff ℝ ∞ (deriv f) := hf.deriv'
      have hb : ContDiff ℝ ∞ b := ((contDiff_const.mul hq').mul hf).add (hq.mul hf')
      have hd : deriv (fun x => q x^(n+1)*f x) = fun x => q x ^ n * b x := by
        funext x
        have h := (((hq.differentiable (by simp) x).hasDerivAt.pow (n+1)).mul
          (hf.differentiable (by simp) x).hasDerivAt).deriv
        change deriv (q^(n+1)*f) x = _
        rw [h]
        change ((n+1:ℕ):ℝ)*q x^(n+1-1)*deriv q x*f x + q x^(n+1)*deriv f x = q x^n * b x
        dsimp [b]
        simp only [Nat.cast_succ, pow_succ]
        ring
      rw [iteratedDeriv_succ', hd, ih hb j (by omega)]
      by_cases h : j = n
      · subst j
        simp [b, ha, Nat.factorial_succ, pow_succ]
        ring
      · simp [h]


namespace Pattern

def halfSine (x : ℝ) := Real.sin (x/2)
def factor (d : ℕ) (x : ℝ) :=
  (2:ℝ)^(d/2) * (if d%2 = 0 then 1 else 2*Real.cos (x/2))

theorem split_trig (x : ℝ) : 1-Real.cos x = 2 * halfSine x ^ 2 ∧
    Real.sin x = 2 * halfSine x * Real.cos (x/2) := by
  have e := Real.cos_two_mul_eq_one_sub (x/2)
  have u := Real.sin_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e u
  unfold halfSine; exact ⟨by linarith,u⟩

theorem factorization (d : ℕ) :
    one.terminal d = fun x => halfSine x ^ d * factor d x := by
  funext x
  simp only [terminal,factor]
  rw [(split_trig x).1,(split_trig x).2,mul_pow,←pow_mul]
  split
  · rw [show 2*(d/2) = d by omega]; ring
  rw [show halfSine x ^ d = halfSine x ^ (2*(d/2)) * halfSine x by
    rw [←pow_succ]; congr 1; omega]; ring

theorem diag_factor (d : ℕ) : (1/2:ℝ)^d * factor d 0 = one.lead 0 d := by
  have e : (1/2:ℝ)^(2*(d/2)) * 2^(d/2) = (1/2:ℝ)^(d/2) := by
    rw [pow_mul,←mul_pow]; norm_num
  simp only [factor,lead]
  split
  · rw [mul_one,←e,show 2*(d/2) = d by omega]
  simp only [zero_div,Real.cos_zero,mul_one]
  conv_lhs => lhs; rhs; rw [show d = 2*(d/2)+1 by omega]
  rw [pow_succ,←e]; ring

theorem diagonal {b : Pattern} {c : ℝ} (a : b.atEvent c) (d j : ℕ) (l : j ≤ d) :
    iteratedDeriv j (b.terminal d) c =
      if j = d then d.factorial * b.lead c d else 0 := by
  cases b with
  | one =>
    have e : deriv halfSine 0 = 1/2 := by
      simpa only [zero_div,Real.cos_zero,one_mul] using! (((hasDerivAt_id' (0:ℝ)).div_const 2).sin).deriv
    have s : ContDiff ℝ ∞ (factor d) := by
      unfold factor
      by_cases u : d%2 = 0 <;> simp [u] <;> fun_prop
    rw [a.one_zero,factorization,power_diagonal (q:=halfSine) (by unfold halfSine; fun_prop)
      s (by simp [halfSine]) d j l,e,mul_assoc,diag_factor]
  | pair z hz =>
    have e : deriv (fun x => Real.cos x-Real.cos z) c = -Real.sin c :=
      ((Real.hasDerivAt_cos c).sub_const _).deriv
    have u : (pair z hz).terminal d = fun x => (Real.cos x-Real.cos z)^d * 1 := by
      ext; simp [terminal]
    rw [u,power_diagonal (Real.contDiff_cos.sub contDiff_const) contDiff_const
      (sub_eq_zero.mpr a.pair_cos) d j l,e,mul_one,lead]

theorem skip_one (d : ℕ) : iteratedDeriv (d+1) (one.terminal d) 0 = 0 := by
  have e := iteratedDeriv_comp_neg (d+1) (one.terminal d) 0
  rw [neg_zero,smul_eq_mul,pow_succ] at e
  rcases show d = 2*(d/2) ∨ d = 2*(d/2)+1 by omega with l|l
  · have h : (fun x => one.terminal d (-x)) = one.terminal d := by
      ext; simp [terminal,show d%2 = 0 by omega]
    rw [h,show (-1:ℝ)^d = 1 by conv_lhs => rw [l,pow_mul]; norm_num] at e
    linarith
  have h : (fun x => one.terminal d (-x)) = fun x => -one.terminal d x := by
    ext; simp [terminal,show d%2 = 1 by omega]
  rw [h,iteratedDeriv_fun_neg,show (-1:ℝ)^d = -1 by conv_lhs => rw [l,pow_succ,pow_mul]; norm_num] at e
  linarith

end Pattern

end Ricci5.Kummer.Terminal
