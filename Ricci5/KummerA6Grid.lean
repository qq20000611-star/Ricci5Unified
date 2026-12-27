import Ricci5.KummerA6Sewing

/-! # Uniform subdivisions commute with every dyadic refinement -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Sewing
variable {E : Type*} [NormedAddCommGroup E] {a b x y z q C D : ℝ}
  {A B : ℝ → ℝ → E}

open Finset
def grid (n : ℕ) (x y : ℝ) (j : ℕ) := x + (j:ℝ) * ((y-x)/n)
def along (A : ℝ → ℝ → E) (p : ℕ → ℝ) (m : ℕ) := ∑ i ∈ range m, A (p i) (p (i+1))
def regular (n : ℕ) (A : ℝ → ℝ → E) (x y : ℝ) := along A (grid n x y) n

variable {m n : ℕ}
theorem start (n : ℕ) (x y : ℝ) : grid n x y 0 = x := by simp [grid]
theorem stop (p : 0 < n) (x y : ℝ) : grid n x y n = y := by
  rw [grid,mul_div_cancel₀ _ (by positivity)]; ring

theorem mono (n : ℕ) (h : x ≤ y) : Monotone (grid n x y) := by
  intro i j k
  unfold grid
  have := sub_nonneg.mpr h
  gcongr

theorem cell (p : 0 < n) (k : Sub a b x y) {j : ℕ} (h : j < n) :
    Sub a b (grid n x y j) (grid n x y (j+1)) := by
  have g := mono n k.order
  exact ⟨k.left.trans ((start n x y).symm.trans_le (g (Nat.zero_le _))),
    g (Nat.le_succ _),((g h).trans_eq (stop p _ _)).trans k.right⟩

theorem pair_sum (f : ℕ → E) (n : ℕ) :
    ∑ j ∈ range (n+n), f j = ∑ j ∈ range n, (f (2*j)+f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+(n+1) = n+n+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ,
      two_mul,add_assoc]

theorem bisect (n : ℕ) (A : ℝ → ℝ → E) (x y : ℝ) :
    regular (n+n) A x y = regular n A x (mid x y) + regular n A (mid x y) y := by
  by_cases z : n = 0
  · simp [z,regular,along]
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast z
  have h (j : ℕ) : grid (n+n) x y j = grid n x (mid x y) j := by
    simp only [grid,mid,Nat.cast_add]
    field_simp
    ring
  have k (j : ℕ) : grid (n+n) x y (n+j) = grid n (mid x y) y j := by
    simp only [grid,mid,Nat.cast_add]
    field_simp
    ring
  unfold regular along
  rw [sum_range_add]
  congr 1
  · simp only [h]
  simp only [add_assoc,k]

theorem paired (n : ℕ) (A : ℝ → ℝ → E) (x y : ℝ) :
    regular (n+n) A x y = regular n (sums A 1) x y := by
  have h (j : ℕ) : grid (n+n) x y (2*j) = grid n x y j := by
    simp only [grid,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
    rw [←two_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have k (j : ℕ) :
      grid (n+n) x y (2*j+1) = mid (grid n x y j) (grid n x y (j+1)) := by
    simp only [grid,mid,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    rw [←two_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  unfold regular along
  rw [pair_sum]
  apply sum_congr rfl
  intro j _
  rw [show 2*j+1+1 = 2*(j+1) by omega,h,h,k]
  rfl

theorem commute (m n : ℕ) (A : ℝ → ℝ → E) (x y : ℝ) :
    sums (regular m A) n x y = regular m (sums A n) x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    change sums (regular m A) n x _ + sums (regular m A) n _ y = _
    rw [ih,ih,←bisect,paired]
    rfl

end Sewing

end Ricci5.A6
