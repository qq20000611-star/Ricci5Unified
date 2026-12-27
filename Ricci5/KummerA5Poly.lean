import Ricci5.KummerA5Family
import Ricci5.HeatPolynomials

/-! # Signed heat polynomials and their complete derivative chains at arbitrary speed -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

open Polynomial
/-- The derivative recurrence of the periodic-phase calculation, here used at general jets. -/
def polyJet : ℕ → ℕ → ℝ → ℝ → ℝ
  | n, 0, s, x => (heatPoly s n).eval x
  | 0, _+1, _, _ => 0
  | n+1, j+1, s, x => ((n:ℝ)+1)*polyJet n j s x

theorem poly_base (n : ℕ) (s x : ℝ) : polyJet n 0 s x = (heatPoly s n).eval x := by
  cases n <;> rfl

theorem poly_space (n j : ℕ) (s x : ℝ) :
    HasDerivAt (polyJet n j s) (polyJet n (j+1) s x) x := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => simpa [polyJet] using (hasDerivAt_const x (1:ℝ))
    | succ n =>
      simpa [polyJet, derivative_heatPoly] using (heatPoly s (n+1)).hasDerivAt x
  | succ j ih =>
    cases n with
    | zero => exact hasDerivAt_const _ _
    | succ n => exact (ih n).const_mul _

theorem poly_time (n j : ℕ) (s x : ℝ) :
    HasDerivAt (fun u => polyJet n j u x) (polyJet n (j+2) s x) s := by
  induction j generalizing n with
  | zero =>
    have h₁ : deriv (polyJet n 0 s) = polyJet n 1 s := funext fun y => (poly_space n 0 s y).deriv
    have h₂ := (poly_space n 1 s x).deriv
    rw [← h₁] at h₂
    have hp : polyJet n 0 s = fun y => (heatPoly s n).eval y := funext (poly_base n s)
    rw [hp] at h₂
    have hpoly : deriv (fun y => (heatPoly s n).eval y) =
        fun y => (derivative (heatPoly s n)).eval y := funext (fun y => (heatPoly s n).deriv (x := y))
    rw [hpoly, Polynomial.deriv] at h₂
    simp only [poly_base, zero_add]
    exact h₂ ▸ heatPoly_time_derivative n x s
  | succ j ih =>
    cases n with
    | zero => exact hasDerivAt_const _ _
    | succ n => exact (ih n).const_mul _

theorem poly_continuous (n j : ℕ) :
    Continuous (fun p : ℝ × ℝ => polyJet n j p.1 p.2) := by
  induction j generalizing n with
  | zero =>
    simp only [poly_base]
    induction n using Nat.twoStepInduction with
    | zero => simpa using (continuous_const : Continuous (fun _ : ℝ × ℝ => (1:ℝ)))
    | one => simpa [heatPoly_succ] using (continuous_snd : Continuous (fun p : ℝ × ℝ => p.2))
    | more n h₀ h₁ => simp_rw [heatPoly_two_step]; fun_prop
  | succ j ih =>
    cases n with
    | zero => exact continuous_const
    | succ n => exact continuous_const.mul (ih n)

theorem poly_jet_origin (n j : ℕ) :
    polyJet n j 0 0 = if j = n then (n.factorial:ℝ) else 0 := by
  induction j generalizing n with
  | zero =>
    cases n <;> simp [polyJet, heatPoly_initial]
  | succ j ih =>
    cases n with
    | zero => simp [polyJet]
    | succ n =>
      simp only [polyJet, ih, Nat.succ.injEq]
      split_ifs with h
      · simp [Nat.factorial_succ]
      · simp


theorem poly_off (n j : ℕ) (l : n < j) (s x : ℝ) : polyJet n j s x = 0 := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    cases n with
    | zero => rfl
    | succ n => rw [polyJet,ih _ (by omega),mul_zero]

theorem poly_initial (n j : ℕ) (l : j ≤ n) (x : ℝ) :
    polyJet n j 0 x = (n.factorial:ℝ) / (n-j).factorial * x^(n-j) := by
  induction j generalizing n with
  | zero =>
    simp [poly_base,heatPoly_initial,div_self (show (n.factorial:ℝ) ≠ 0 by positivity)]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [polyJet,ih n (by omega),Nat.succ_sub_succ_eq_sub,Nat.factorial_succ]
      push_cast; ring

def monomial (p : Params) (c : ℝ) (n : ℕ) : Chain :=
  fun j u => polyJet n j (p.a*(u.1-p.T)) (u.2-c)

theorem monomial_smooth (p : Params) (c : ℝ) (n : ℕ) : SmoothHeat p (monomial p c n) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j t x
    simpa only [mul_one,Function.comp_def] using!
      (poly_space n j (p.a*(t-p.T)) (x-c)).comp x ((hasDerivAt_id' x).sub_const c)
  · intro j t x
    simpa only [mul_one,mul_comm _ p.a,Function.comp_def] using!
      (poly_time n j (p.a*(t-p.T)) (x-c)).comp t
        (((hasDerivAt_id' t).sub_const p.T).const_mul p.a)
  intro j
  exact (poly_continuous n j).comp (show Continuous
    (fun u : Point => (p.a*(u.1-p.T),u.2-c)) by fun_prop)

theorem monomial_event (p : Params) (c : ℝ) (n j : ℕ) :
    monomial p c n j (event p c) = if j = n then (n.factorial:ℝ) else 0 := by
  simp only [monomial,event,sub_self,mul_zero,poly_jet_origin]

end Ricci5.Kummer.Terminal
