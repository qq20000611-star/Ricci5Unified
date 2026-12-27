import Ricci5.KummerA5Hermite
import Ricci5.KummerA5Gaussian
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Gaussian-weighted Rolle arguments for consecutive Hermite polynomials -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

open Polynomial

variable {a x y : ℝ} {n : ℕ}

def weightedH (a : ℝ) (n : ℕ) (x : ℝ) :=
  H a n x * Real.exp (-(1/(4*a))*x^2)

theorem weightedH_decay (h : 0 < a) (n : ℕ) : Tendsto (weightedH a n) atTop (𝓝 0) := by
  let b := 1/(4*a)
  have d : 0 < b := by unfold b; positivity
  suffices ∀ q : Polynomial ℝ, Tendsto (fun x => q.eval x * Real.exp (-b*x^2)) atTop (𝓝 0) from
    this (heatPoly (-a) n)
  intro q
  induction q using Polynomial.induction_on' with
  | add g f u v =>
    simpa only [eval_add,add_mul,add_zero] using! u.add v
  | monomial k c =>
    have l := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg d k).tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp <| tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.mpr one_half_pos))
    simpa [mul_assoc] using! l.const_mul c

theorem weightedH_deriv (h : 0 < a) (n : ℕ) (x : ℝ) :
    HasDerivAt (weightedH a n) (-(1/(2*a)) * weightedH a (n+1) x) x := by
  have e := ((hasDerivAt_pow 2 x).const_mul (-(1/(4*a)))).exp
  refine ((H_deriv a n x).mul e).congr_deriv ?_
  simp only [weightedH,H_raising a n,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp; ring

theorem weightedH_continuous (h : 0 < a) (n : ℕ) : Continuous (weightedH a n) :=
  continuous_iff_continuousAt.mpr fun x => (weightedH_deriv h n x).continuousAt

theorem weightedH_root (h : 0 < a) (n : ℕ) (x : ℝ) :
    -(1/(2*a))*weightedH a n x = 0 ↔ H a n x = 0 := by
  simp [weightedH,Real.exp_ne_zero,h.ne']

theorem next_between (h : 0 < a) (l : x < y) (i : H a n x = 0) (j : H a n y = 0) :
    ∃ z ∈ Ioo x y, H a (n+1) z = 0 := by
  obtain ⟨z,k,e⟩ := exists_hasDerivAt_eq_zero l (weightedH_continuous h n).continuousOn
    (by simp [weightedH,i,j])
    (f':=fun z => -(1/(2*a))*weightedH a (n+1) z) (fun t _ => weightedH_deriv h n t)
  exact ⟨z,k,(weightedH_root h _ _).mp e⟩

theorem prev_between (a : ℝ) (l : x < y) (i : H a (n+1) x = 0) (j : H a (n+1) y = 0) :
    ∃ z ∈ Ioo x y, H a n z = 0 := by
  obtain ⟨z,k,e⟩ := exists_hasDerivAt_eq_zero (f:=H a (n+1))
    (f':=fun z => ((n:ℝ)+1)*H a n z) l
    (fun t _ => (H_prev a n t).continuousAt.continuousWithinAt) (i.trans j.symm)
    (fun t _ => H_prev a n t)
  exact ⟨z,k,(mul_eq_zero.mp e).resolve_left (by positivity)⟩

end Ricci5.Kummer.Terminal
