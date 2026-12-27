import Ricci5.KummerA5Seed
import Ricci5.KummerA5Interlace

/-! # Signed leading heat terms, with the extra order for the single-event seed -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def gain : Pattern → ℕ
  | .one => 2
  | .pair _ _ => 1
theorem gain_pos (b : Pattern) : 0 < gain b := by cases b <;> simp [gain]

def model (p : Params) (b : Pattern) (c : ℝ) (i : Fin 2) (j : ℕ) (s y : ℝ) :=
  b.lead c (p.d i) * polyJet (p.d i) j (-p.a*s) y

def remainder (p : Params) (b : Pattern) (c : ℝ) (i : Fin 2) : Chain :=
  seedHeat p b i - b.lead c (p.d i) • monomial p c (p.d i)

theorem remainder_smooth (p : Params) (b : Pattern) (c : ℝ) (i : Fin 2) :
    SmoothHeat p (remainder p b c i) :=
  (seed_smooth p b i).sub ((monomial_smooth _ _ _).smul _)

variable {b : Pattern} {c : ℝ}

theorem remainder_vanish (p : Params) (e : b.atEvent c) (i : Fin 2) :
    Vanish p c (remainder p b c i) (p.d i + gain b) := by
  intro j l
  rw [remainder,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    monomial_event]
  rcases le_or_gt j (p.d i) with h|h
  · rw [seed_diagonal p e i _ h]
    split <;> ring
  rw [ite_eq_right h.ne',mul_zero,sub_zero]
  cases b with
  | pair z hz => simp only [gain] at l; omega
  | one =>
    simp only [gain] at l
    rw [show j = p.d i+1 by omega,event,(seed_smooth _ _ _).trace,seed_final,e.one_zero]
    exact Pattern.skip_one _

theorem model_cont (p : Params) (b : Pattern) (c : ℝ) (i : Fin 2) (j : ℕ) :
    Continuous (fun u : Point => model p b c i j u.1 u.2) :=
  continuous_const.mul ((poly_continuous _ _).comp
    (show Continuous (fun u : Point => (-p.a*u.1,u.2)) by fun_prop))

theorem model_diff (p : Params) (b : Pattern) (c : ℝ) (i : Fin 2) (j : ℕ) (s y : ℝ) :
    HasDerivAt (model p b c i j s) (model p b c i (j+1) s y) y :=
  (poly_space _ _ _ _).const_mul _

theorem model_H (p : Params) (b : Pattern) (c : ℝ) (i : Fin 2) (y : ℝ) :
    model p b c i 0 1 y = b.lead c (p.d i) * H p.a (p.d i) y := by
  rw [model,mul_one,poly_base,H]

theorem model_H' (p : Params) (b : Pattern) (c : ℝ) (i : Fin 2) (y : ℝ) :
    model p b c i 1 1 y = b.lead c (p.d i) * deriv (H p.a (p.d i)) y := by
  rw [model,mul_one,(H_deriv _ _ _).deriv]

theorem model_root {p : Params} {x : ℝ} (e : b.atEvent c) (u : x ∈ rootsH p.a p.n) :
    model p b c 0 0 1 x = 0 ∧ model p b c 0 1 1 x ≠ 0 ∧ model p b c 1 0 1 x ≠ 0 := by
  have h := mem_rootsH.mp u
  have d := (interlace p.speed p.n).2.2.1 _ u
  rw [model_H,model_H',model_H,Params.d_zero,Params.d_one,Params.k,(H_deriv _ _ _).deriv,h,mul_zero]
  exact ⟨rfl,mul_ne_zero (e.nonzero _) d.1,mul_ne_zero (e.nonzero _) d.2⟩

end Ricci5.Kummer.Terminal
