import Ricci5.KummerA2Oscillation
import Ricci5.KummerA2Jets
import Mathlib.Data.Set.Finite.List

/-! # Uniform constants for finite sets of parabolic derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

theorem length_degree (w : Word) : w.length ≤ degree w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    cases i <;> simp only [List.length_cons,degree_cons,cost] <;> omega

theorem finite_degree (k : ℕ) : {w : Word | degree w ≤ k}.Finite :=
  (List.finite_length_le Dir k).subset fun w h => (length_degree w).trans h

def uptoSet (k : ℕ) (f : Word → ℝ) := insert 1 (f '' {w : Word | degree w ≤ k})
def upto (k : ℕ) (f : Word → ℝ) := sSup (uptoSet k f)

theorem upto_bdd (k : ℕ) (f : Word → ℝ) : BddAbove (uptoSet k f) :=
  (((finite_degree k).image f).insert _).bddAbove
theorem upto_one (k : ℕ) (f : Word → ℝ) : 1 ≤ upto k f :=
  le_csSup (upto_bdd k f) (mem_insert _ _)
theorem upto_pos (k : ℕ) (f : Word → ℝ) : 0 < upto k f := zero_lt_one.trans_le (upto_one _ _)
theorem upto_le {k : ℕ} {w : Word} (f : Word → ℝ) (h : degree w ≤ k) :
    f w ≤ upto k f :=
  le_csSup (upto_bdd k f) (mem_insert_of_mem _ (mem_image_of_mem f h))

def orders (k : ℕ) (a : ℝ) (w : Word) : ℝ := k+a-degree w
def sumCost (B : ℝ) (k : ℕ) (a : ℝ) :=
  upto k (fun w => geom (orders k a w) * B^(orders k a w))

structure Fraction (a : ℝ) : Prop where
  pos : 0 < a
  lt : a < 1

variable {k : ℕ} {w : Word} {a : ℝ}

theorem Fraction.order (p : Fraction a) (h : degree w ≤ k) : 0 < orders k a w := by
  unfold orders
  linarith [p.pos,show (degree w : ℝ) ≤ k by exact_mod_cast h]

theorem Fraction.next (p : Fraction a) : 0 < 1 + a := by linarith [p.pos]
theorem Fraction.two (p : Fraction a) : 1+a < 2 := by linarith [p.lt]
theorem Fraction.par (p : Fraction a) : 0 < parCost a :=
  mul_pos (by norm_num) (modulus_pos p.pos p.lt)
theorem Fraction.tick (p : Fraction a) : 0 < timeCost (1+a) :=
  mul_pos (by norm_num) (modulus_pos p.next p.two)

theorem order_space (k a i w) : orders k a (some i::w) = orders k a w - 1 := by
  simp only [orders,degree_cons,cost,Nat.cast_add,Nat.cast_one]; ring
theorem order_time (k a w) : orders k a (none::w) = orders k a w - 2 := by
  simp only [orders,degree_cons,cost,Nat.cast_add,Nat.cast_ofNat]; ring

theorem order_eq (h : degree w = k) (a : ℝ) : orders k a w = a := by simp [orders,h]
theorem order_pre (h : degree w + 1 = k) (a : ℝ) : orders k a w = 1+a := by
  simp only [←h,orders,Nat.cast_add,Nat.cast_one]; ring

end Ricci5.Kummer.AxisHeat
