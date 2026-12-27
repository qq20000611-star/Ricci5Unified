import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Dyadic summation of Banach-valued increments with superlinear defect -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Sewing
variable {E : Type*} [NormedAddCommGroup E] {a b x y z q C D : ℝ}
  {A B : ℝ → ℝ → E}

def mid (x y : ℝ) := (x+y)/2
def ratio (q : ℝ) := 2/(2:ℝ)^q

theorem ratio_pos (q : ℝ) : 0 < ratio q := by unfold ratio; positivity

theorem ratio_lt (h : 1 < q) : ratio q < 1 := by
  rw [ratio,div_lt_one (by positivity)]
  simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) h

/-- A subinterval, possibly reduced to a point. -/
structure Sub (a b x y : ℝ) : Prop where
  left : a ≤ x
  order : x ≤ y
  right : y ≤ b

theorem Sub.first (k : Sub a b x y) : x ∈ Icc a b := ⟨k.left,k.order.trans k.right⟩
theorem Sub.last (k : Sub a b x y) : y ∈ Icc a b := ⟨k.left.trans k.order,k.right⟩
theorem Sub.leading (k : Sub a b x y) : Sub a b x (mid x y) := by
  have h := k.order
  exact ⟨k.left,by unfold mid; linarith,(by unfold mid; linarith [k.right])⟩
theorem Sub.trailing (k : Sub a b x y) : Sub a b (mid x y) y := by
  have h := k.order
  exact ⟨by unfold mid; linarith [k.left],by unfold mid; linarith,k.right⟩

def sums (A : ℝ → ℝ → E) : ℕ → ℝ → ℝ → E
  | 0 => A
  | n+1 => fun x y => sums A n x (mid x y) + sums A n (mid x y) y

structure Control (A : ℝ → ℝ → E) (a b C q : ℝ) : Prop where
  pos : 1 < q
  nn : 0 ≤ C
  bound : ∀ ⦃x y⦄, Sub a b x y → ∀ z ∈ Icc x y,
    dist (A x y) (A x z + A z y) ≤ C*(y-x)^q

theorem halves (h : x ≤ y) (C q : ℝ) (n : ℕ) :
    C*(mid x y-x)^q * ratio q^n + C*(y-mid x y)^q * ratio q^n =
      C*(y-x)^q * ratio q^(n+1) := by
  rw [show mid x y-x = (y-x)/2 by unfold mid; ring,
    show y-mid x y = (y-x)/2 by unfold mid; ring,Real.div_rpow (sub_nonneg.mpr h)
      (by norm_num : (0:ℝ) ≤ 2),pow_succ]
  unfold ratio
  ring

theorem estimate (n : ℕ) (h : ∀ ⦃u v⦄, Sub a b u v → dist (A u v) (B u v) ≤ C*(v-u)^q)
    (k : Sub a b x y) :
    dist (sums A n x y) (sums B n x y) ≤ C*(y-x)^q * ratio q^n := by
  induction n generalizing x y with
  | zero => simpa only [sums,pow_zero,mul_one] using h k
  | succ n ih =>
    rw [sums,sums,← halves k.order]
    exact (dist_add_add_le _ _ _ _).trans (add_le_add (ih k.leading) (ih k.trailing))

theorem shift (n : ℕ) (A : ℝ → ℝ → E) (x y : ℝ) :
    sums (sums A 1) n x y = sums A (n+1) x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    change sums (sums A 1) n x _ + sums (sums A 1) n _ y = _
    rw [ih,ih]; rfl

theorem Control.step (h : Control A a b C q) (k : Sub a b x y) (n : ℕ) :
    dist (sums A n x y) (sums A (n+1) x y) ≤ C*(y-x)^q * ratio q^n := by
  rw [←shift]
  exact estimate n (fun _ _ t => h.bound t _ ⟨t.leading.order,t.trailing.order⟩) k

end Sewing

end Ricci5.A6
