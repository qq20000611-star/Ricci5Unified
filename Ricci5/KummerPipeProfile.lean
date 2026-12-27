import Ricci5.KummerVoyageTerminal

/-! # Explicit heat supersolution on the punctured flat product -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pipe

open Kummer.AxisHeat Outer
open scoped RealInnerProductSpace
variable {z y : Y} {x : E} {a b c C r s t M T ε : ℝ} {F G H : Field} {i j : Ix}
    {P Q : ℝ → ℝ}

def u (z : Y) := ‖off z.2‖^2 + z.1
def flow (z : Y) := (Real.sqrt (u z))⁻¹
def drift (z : Y) := bubble 1 (‖off z.2‖^2) + (z.2 0)^2 + 11*z.1
def roof (M ε : ℝ) (z : Y) := M*flow z + ε*drift z

def side (T : ℝ) := {z : Y | z ∈ slab T ∧ 0 < ‖off z.2‖}

theorem positive (h : z ∈ side T) : 0 < u z := add_pos_of_pos_of_nonneg
  (sq_pos_of_pos h.2) h.1.1

theorem sum (p : Curves P a) (q : Curves Q b) :
    Curves (fun t => P t + Q t) (a+b) := by
  obtain ⟨f,h,u⟩ := p
  obtain ⟨g,b,v⟩ := q
  exact ⟨_,(h.and b).mono (fun _ d => d.1.add d.2),u.add v⟩

theorem derivative {v : ℝ} (h : HasDerivAt P v s) (a : 0 < P s) :
    HasDerivAt (fun t => (Real.sqrt (P t))⁻¹) (-v/(2*Real.sqrt (P s)^3)) s := by
  have m := Real.sqrt_pos.mpr a
  refine ((h.sqrt a.ne').inv m.ne').congr_deriv ?_
  field_simp

def coef (u b k : ℝ) := 3*b^2/Real.sqrt u^5 - k/Real.sqrt u^3

theorem second (h : ∀ t, HasDerivAt P (2*b+2*c*t) t) (q : 0 < P 0) :
    Curves (fun t => (Real.sqrt (P t))⁻¹) (coef (P 0) b c) := by
  let g := fun t => 2*b+2*c*t
  have d : HasDerivAt g (2*c) 0 := by
    simpa only [g,mul_one] using! ((hasDerivAt_id' (0:ℝ)).const_mul (2*c)).const_add (2*b)
  refine ⟨fun t => -g t/(2*Real.sqrt (P t)^3),?_,?_⟩
  · filter_upwards [(h 0).continuousAt.eventually (lt_mem_nhds q)] with t r
    exact derivative (h t) r
  have m := Real.sqrt_pos.mpr q
  refine (d.neg.div ((((h 0).sqrt q.ne').pow 3).const_mul 2) (by simp only [Pi.pow_apply]; positivity)).congr_deriv ?_
  simp only [g,coef,mul_zero,add_zero,Pi.pow_apply,Pi.neg_apply]
  field_simp
  ring

end Ricci5.Pipe
