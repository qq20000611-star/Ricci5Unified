import Ricci5.KummerA6Grid
import Ricci5.KummerA6Restricted

/-! # Agreement of the limiting integral with every fixed fold subdivision -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Sewing
variable {E : Type*} [NormedAddCommGroup E] {a b x y z q C D : ℝ}
  {A B : ℝ → ℝ → E}

open Finset
variable {m n : ℕ}

theorem Control.self (h : Control A a b C q) (t : x ∈ Icc a b) : A x x = 0 := by
  have d := h.bound ⟨t.1,le_rfl,t.2⟩ x ⟨le_rfl,le_rfl⟩
  rw [sub_self,Real.zero_rpow (zero_lt_one.trans h.pos).ne',mul_zero] at d
  exact add_left_cancel ((dist_le_zero.mp d).symm.trans (add_zero _).symm)

theorem Control.prefix (h : Control A a b C q) (k : Sub a b x y)
    {p : ℕ → ℝ} (g : Monotone p) (w : p 0 = x) (d : p n ≤ y) :
    dist (A x (p n)) (along A p n) ≤ (n:ℝ)*C*(y-x)^q := by
  have c := h.nn
  have r := zero_lt_one.trans h.pos
  induction n with
  | zero => simp [w,along,h.self k.first]
  | succ n ih =>
    have u := w.symm.trans_le (g (Nat.zero_le n))
    have v := g (Nat.le_succ n)
    have t := h.bound (show Sub a b x (p (n+1)) from ⟨k.left,u.trans v,d.trans k.right⟩)
      (p n) ⟨u,v⟩
    have b := t.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sub_nonneg.mpr (u.trans v)) (sub_le_sub d le_rfl) r.le) c)
    rw [along,sum_range_succ]
    apply (dist_triangle _ (A x (p n)+A (p n) (p (n+1))) _).trans
    rw [dist_add_right]
    have e := ih (v.trans d)
    unfold along at e
    rw [Nat.cast_succ]
    linarith only [b,e]

theorem Control.regular_bound (h : Control A a b C q) (k : Sub a b x y) (p : 0 < n) :
    dist (A x y) (regular n A x y) ≤ (n:ℝ)*C*(y-x)^q := by
  have u := h.prefix k (mono n k.order) (start _ _ _) (stop p _ _).le
  rwa [stop p] at u

variable [CompleteSpace E]

theorem Control.grid_sum (h : Control A a b C q) (k : Sub a b x y) (p : 0 < n) :
    value A x y = regular n (value A) x y := by
  have t := h.compare (B:=regular n A) k (fun _ _ w => h.regular_bound w p)
  simp only [commute,regular,along] at t
  apply tendsto_nhds_unique t
  exact tendsto_finsetSum _ fun i l => h.limit (cell p k (mem_range.mp l))

omit [CompleteSpace E] in
theorem split_grid {j : ℕ} (p : 0 < j) (v : j < n) (A : ℝ → ℝ → E) (x y : ℝ) :
    regular n A x y = regular j A x (grid n x y j) + regular (n-j) A (grid n x y j) y := by
  have w : 0 < (n:ℝ) := by exact_mod_cast p.trans v
  have s : (j:ℝ) < n := by exact_mod_cast v
  have f (i) : grid n x y i = grid j x (grid n x y j) i := by
    unfold grid
    field_simp
    ring
  have g (i) : grid n x y (j+i) = grid (n-j) (grid n x y j) y i := by
    simp only [grid,Nat.cast_add,Nat.cast_sub v.le]
    have : 0 < (n:ℝ)-j := sub_pos.mpr s
    field_simp
    ring
  unfold regular along
  conv_lhs => lhs; arg 1; rw [← Nat.add_sub_of_le v.le]
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [f i,f (i+1)]
  exact sum_congr rfl fun i _ => by rw [add_assoc,g,g]

theorem Control.cut_grid (h : Control A a b C q) (k : Sub a b x y)
    (p : 0 < n) {j : ℕ} (d : j ≤ n) :
    value A x y = value A x (grid n x y j) + value A (grid n x y j) y := by
  rcases (Nat.zero_le j).eq_or_lt with e|e
  · rw [←e,start,h.diagonal k.first,zero_add]
  rcases d.eq_or_lt with rfl|r
  · rw [stop p,h.diagonal k.last,add_zero]
  have i := (start n x y).symm.trans_le (mono n k.order (Nat.zero_le j))
  have t := (mono n k.order d).trans_eq (stop p _ _)
  rw [h.grid_sum k p,split_grid e r,← h.grid_sum ⟨k.left,i,t.trans k.right⟩ e,
    ← h.grid_sum ⟨k.left.trans i,t,k.right⟩ (Nat.sub_pos_of_lt r)]

end Sewing

end Ricci5.A6
