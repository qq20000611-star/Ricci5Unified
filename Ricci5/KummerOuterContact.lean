import Ricci5.KummerOuterRatio

/-! # Contact of a positive periodic subsolution with a strict supporting pole -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a r k : ℝ} {P Q : ℝ → ℝ} {B : Cover} {j : Ix}

structure Contact (B : Cover) (T k : ℝ) (F : Field) (z : Y) : Prop where
  top : z ∈ slab T
  time : 0 < z.1
  away : 0 < B.radius.ρ z.2
  pos : 0 < k
  equal : F z = k * (poleValue B z.2 + charge B*z.1)
  le : ∀ y ∈ slab T, 0 < B.radius.ρ y.2 → F y ≤ k * (poleValue B y.2 + charge B*y.1)

theorem cost_pos (l : z ∈ slab T) (b : 0 < B.radius.ρ z.2) :
    0 < poleValue B z.2 + charge B*z.1 :=
  add_pos_of_pos_of_nonneg (pole_pos' b) (mul_nonneg (charge_pos B).le l.1)

theorem Border.contact (h : Border B T M F) (j : y ∈ slab T)
    (a : 0 < B.radius.ρ y.2) (p : 0 < F y) : ∃ z k, Contact B T k F z := by
  obtain ⟨z,l,u⟩ := h.period.maximum (j.1.trans j.2) h.ratio
  have r : 0 < quotient B F z :=
    lt_of_lt_of_le (by rw [quotient_eq F a]; exact div_pos p (cost_pos j a)) (u y j)
  have b : 0 < B.radius.ρ z.2 := by
    by_contra! e
    have d := le_antisymm e (B.radius.nn _)
    simp [quotient,depth,d,(cap_pos B).le] at r
  have w := quotient_eq F (z:=z) b
  have m : 0 < z.1 := by
    by_contra! e
    obtain ⟨t,x⟩ := z
    have d : t = 0 := le_antisymm e l.1
    subst t
    simp [quotient,h.initial _ b] at r
  refine ⟨z,_,l,m,b,r,(eq_div_iff (cost_pos l b).ne').mp w |>.symm,?_⟩
  intro x t k
  exact (div_le_iff₀ (cost_pos t k)).mp ((quotient_eq F k).symm.trans_le (u x t))

end Ricci5.Outer
