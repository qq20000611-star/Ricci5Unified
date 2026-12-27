import Ricci5.KummerA5Poly

/-! # The terminating series, with the factorial normalization of the Duhamel moments -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def sectionSum (F : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  ∑ i ∈ Finset.range (n+1), (F i 0 / i.factorial)*s^i

@[simp] theorem sectionSum_zero (F : ℕ → ℝ → ℝ) (n : ℕ) : sectionSum F n 0 = F 0 0 := by
  rw [sectionSum,Finset.sum_range_succ']; simp

theorem sectionSum_deriv (F : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (sectionSum F (n+1)) (sectionSum (fun i => F (i+1)) n s) s := by
  have e : sectionSum F (n+1) = fun x =>
      (∑ i ∈ Finset.range (n+1), F (i+1) 0 / (i+1).factorial * x^(i+1)) + F 0 0 := by
    funext; rw [sectionSum,Finset.sum_range_succ']; simp
  rw [e]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro i _
  refine ((hasDerivAt_pow (i+1) s).const_mul _).congr_deriv ?_
  rw [Nat.factorial_succ,Nat.add_sub_cancel]
  push_cast; field_simp

theorem exact_series {F : ℕ → ℝ → ℝ} (d : ∀ j t, HasDerivAt (F j) (F (j+1) t) t)
    (n : ℕ) (z : ∀ t, F (n+1) t = 0) (s : ℝ) : F 0 s = sectionSum F n s := by
  induction n generalizing F s with
  | zero =>
    have h := is_const_of_deriv_eq_zero (f:=F 0) (fun t => (d 0 t).differentiableAt)
      (fun t => (d 0 t).deriv.trans (z _)) s 0
    simpa [sectionSum] using h
  | succ n ih =>
    have u (t : ℝ) : HasDerivAt (fun x => F 0 x - sectionSum F (n+1) x) 0 t := by
      refine ((d 0 t).sub (sectionSum_deriv F n t)).congr_deriv ?_
      exact sub_eq_zero.mpr (ih (F:=fun i => F (i+1)) (fun i => d (i+1)) z t)
    have h := is_const_of_deriv_eq_zero (f:=fun x => F 0 x - sectionSum F (n+1) x)
      (fun t => (u t).differentiableAt) (fun t => (u t).deriv) s 0
    simpa only [sectionSum_zero,sub_self,sub_eq_zero] using h

def Q (a : ℝ) (n : ℕ) (x v : ℝ) := (heatPoly (a*v) n).eval x / n.factorial

theorem Q_series (a : ℝ) (n : ℕ) (x v : ℝ) :
    Q a n x v = ∑ i ∈ Finset.range (n/2+1),
      a^i * x^(n-2*i) * v^i / ((n-2*i).factorial * (i.factorial:ℝ)) := by
  have e := exact_series (F:=fun i t => polyJet n (2*i) t x)
    (fun i t => by rw [Nat.mul_succ]; exact poly_time _ _ _ _) (n/2)
    (fun t => poly_off n _ (by omega) t x) (a*v)
  simp only [Nat.mul_zero,poly_base,sectionSum] at e
  rw [Q,e,Finset.sum_div]
  refine Finset.sum_congr rfl fun i l => ?_
  rw [poly_initial _ _ (by have := Finset.mem_range.mp l; omega),mul_pow]
  field_simp

def Qchain (p : Params) (c : ℝ) (i : Fin (p.k+1)) : Chain :=
  ((i.val.factorial:ℝ)⁻¹) • monomial p c i

theorem Qchain_smooth (p : Params) (c : ℝ) (i : Fin (p.k+1)) :
    SmoothHeat p (Qchain p c i) := (monomial_smooth p c i).smul _

theorem Qchain_base (p : Params) (c : ℝ) (i : Fin (p.k+1)) (u : Point) :
    Qchain p c i 0 u = Q p.a i (u.2-c) (u.1-p.T) := by
  simp [Qchain,monomial,poly_base,Q,div_eq_inv_mul]

theorem Qchain_event (p : Params) (c : ℝ) (i j : Fin (p.k+1)) :
    Qchain p c i j (event p c) = if j = i then 1 else 0 := by
  rw [Qchain,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,monomial_event]
  by_cases h : j = i
  · subst j; simp [inv_mul_cancel₀ (show (i.val.factorial:ℝ) ≠ 0 by positivity)]
  simp [h,show j.val ≠ i.val from fun e => h (Fin.ext e)]

end Ricci5.Kummer.Terminal
