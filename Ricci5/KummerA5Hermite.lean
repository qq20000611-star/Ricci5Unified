import Ricci5.KummerA5Series

/-! # The Hermite polynomials with diffusivity a, their degree, and simple real roots -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

open Polynomial

theorem heat_monic (t : ℝ) (n : ℕ) :
    (heatPoly t n).Monic ∧ (heatPoly t n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [heatPoly_succ]
    have d := natDegree_X_mul ih.1.ne_zero
    have e : (C (2*t) * derivative (heatPoly t n)).natDegree <
        (Polynomial.X * heatPoly t n).natDegree := by
      apply natDegree_mul_le.trans_lt
      rw [d,natDegree_C,zero_add]
      exact (natDegree_derivative_le _).trans_lt (by omega)
    exact ⟨(monic_X.mul ih.1).add_of_left (degree_lt_degree e),
      (natDegree_add_eq_left_of_natDegree_lt e).trans (by rw [d,ih.2])⟩

def H (a : ℝ) (n : ℕ) (y : ℝ) := (heatPoly (-a) n).eval y
def rootsH (a : ℝ) (n : ℕ) := (heatPoly (-a) n).roots.toFinset

variable {a x y : ℝ} {n : ℕ}

@[simp] theorem mem_rootsH : x ∈ rootsH a n ↔ H a n x = 0 := by
  rw [rootsH,Multiset.mem_toFinset,mem_roots (heat_monic _ _).1.ne_zero]; rfl

theorem rootsH_bound (a : ℝ) (n : ℕ) : (rootsH a n).card ≤ n :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (heat_monic _ _).2)

@[simp] theorem H_zero (a x : ℝ) : H a 0 x = 1 := by simp [H]
@[simp] theorem H_one (a x : ℝ) : H a 1 x = x := by simp [H,heatPoly_succ]

theorem H_deriv (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (H a n) (polyJet n 1 (-a) x) x := by
  have e : H a n = polyJet n 0 (-a) := funext fun _ => (poly_base _ _ _).symm
  rw [e]; exact poly_space n 0 (-a) x

theorem H_prev (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (H a (n+1)) (((n:ℝ)+1)*H a n x) x := by
  simpa only [polyJet,poly_base,H] using! H_deriv a (n+1) x

theorem H_raising (a : ℝ) (n : ℕ) (x : ℝ) :
    H a (n+1) x = x * H a n x - 2*a*polyJet n 1 (-a) x := by
  cases n with
  | zero => simp [polyJet]
  | succ n => rw [H,H,heatPoly_two_step,polyJet,poly_base]; ring

theorem simple_H (h : 0 < a) (e : H a n x = 0) : polyJet n 1 (-a) x ≠ 0 := by
  intro q
  exact no_common_heat_root (neg_ne_zero.mpr h.ne') n x ⟨e,
    (H_raising a n x).trans (by rw [e,q]; ring)⟩

theorem H_sign (a : ℝ) (n : ℕ) (x : ℝ) :
    H a n (-x) = (-1:ℝ)^n * H a n x := by
  have k := heatPoly_parabolic_scaling n (-1) x (-a)
  simpa [H] using! k

theorem even_H_nonzero (h : 0 < a) (m : ℕ) : H a (2*m) 0 ≠ 0 := by
  intro e
  have k := H_sign a (2*m+1) 0
  rw [neg_zero,pow_succ,pow_mul] at k
  norm_num at k
  have z : H a (2*m+1) 0 = 0 := by linarith
  exact no_common_heat_root (neg_ne_zero.mpr h.ne') (2*m) 0 ⟨e,z⟩

end Ricci5.Kummer.Terminal
