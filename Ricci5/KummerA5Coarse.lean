import Ricci5.KummerA5Tip

/-! # Cancelling a caloric jet and bounding the two high derivatives of the old-time sum -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

abbrev Chain := ℕ → Fn

/-- V j is the jth spatial derivative. Time advances the heat jet by two. -/
structure Caloric (p : Params) (V : Chain) : Prop where
  space : ∀ j t x, HasDerivAt (fun z => V j (t,z)) (V (j+1) (t,x)) x
  time : ∀ j t x, HasDerivAt (fun s => V j (s,x)) (p.a * V (j+2) (t,x)) t

def Cancels (p : Params) (c : ℝ) (f : Fn) (V : Chain) :=
  ∀ j ≤ p.k, coeff p c f j + V j (event p c) = 0

def High (p : Params) (c : ℝ) (V : Chain) (M : ℝ) :=
  ∀ j, p.k < j → j ≤ p.k+2 → Bdd (patch p c p.base) (V j) M

structure Matched (p : Params) (c ε : ℝ) (f : Fn) (V : Chain) (M : ℝ) : Prop where
  input : Input₁ p c ε f M
  homogeneous : Caloric p V
  cancel : Cancels p c f V
  high : High p c V M

def level (p : Params) := scale p.base
def old (p : Params) (f : Fn) (V : Chain) (n : ℕ) := pastSum p f n + V

variable {p : Params} {c ε M r : ℝ} {f : Fn} {V : Chain} {j n : ℕ} {u : Point}

theorem level_pos (p : Params) (n : ℕ) : 0 < level p n := scale_pos p.base_pos _
theorem level_le (p : Params) (n : ℕ) : level p n ≤ p.base := scale_le p.base_pos _

def Coarse (p : Params) (c ε : ℝ) (j : ℕ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ ⦃f V M⦄, Matched p c ε f V M → ∀ n,
    Bdd (patch p c (level p n)) (old p f V n j) (C * M * level p n ^ exponent p j)

theorem coarse_high (c ε : ℝ) (l : p.k < j) (q : j ≤ p.k+2) : Coarse p c ε j := by
  have d := neg_pos.mpr (exponent_high l)
  let L := expense p c ε * geom (-exponent p j)
  let H := p.base ^ (-exponent p j)
  have h : 0 < H := Real.rpow_pos_of_pos p.base_pos _
  have y : 0 < L := mul_pos (expense_pos _ _ _) (geom_pos d)
  refine ⟨L+H,by positivity,?_⟩
  intro f V M a n u s
  have i := a.input.past_high n s l q
  have w := a.high j l q u (s.inc (level_le p n))
  have z := Real.rpow_le_rpow (level_pos p n).le (level_le p n) d.le
  have g : M ≤ H * M * level p n ^ exponent p j := by
    calc
      M = (level p n ^ (-exponent p j)) * M * level p n ^ exponent p j := by
        rw [mul_right_comm,←Real.rpow_add (level_pos p n),neg_add_cancel,Real.rpow_zero,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z a.input.nn)
        (Real.rpow_nonneg (level_pos p n).le _)
  rw [add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (i.trans_eq (by unfold L level; ring)) (w.trans g))

theorem Matched.remainder (a : Matched p c ε f V M) (l : j ≤ p.k) (n : ℕ) :
    |old p f V n j (event p c)| ≤
      expense p c ε * geom (exponent p j) * M * level p n ^ exponent p j := by
  have g := a.cancel j l
  rw [old,Pi.add_apply,Pi.add_apply,show V j (event p c) = -coeff p c f j by linarith,
    ←sub_eq_add_neg,abs_sub_comm]
  exact (a.input.coeff_gap l n).trans_eq (by unfold level; ring)

end Ricci5.Kummer.Terminal
