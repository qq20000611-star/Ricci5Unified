import Ricci5.KummerOuterTest

/-! # The Newtonian pole with a quadratic correction in codimension four -/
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

def bubble (c u : ℝ) := u⁻¹ + c * u
def curvature (c b k u : ℝ) := 8*b^2/u^3 - 2*k/u^2 + 2*c*k

theorem bubble_derivative (a : P 0 ≠ 0)
    (h : ∀ t, HasDerivAt P (2*b+2*k*t) t) (c : ℝ) :
    Curves (fun t => bubble c (P t)) (curvature c b k (P 0)) := by
  let g := fun t => 2*b+2*k*t
  have d : HasDerivAt g (2*k) 0 := by
    simpa only [g,mul_one] using! ((hasDerivAt_id' (0:ℝ)).const_mul (2*k)).const_add (2*b)
  refine ⟨fun t => -g t / (P t)^2 + c*g t,?_,?_⟩
  · filter_upwards [(h 0).continuousAt.eventually_ne a] with t u
    exact ((h t).inv u).add ((h t).const_mul c)
  have w := (d.neg.div ((h 0).pow 2) (pow_ne_zero _ a)).add (d.const_mul c)
  refine w.congr_deriv ?_
  simp [curvature,g]
  field_simp
  ring

def hit (x : E) (j : Ix) := inner ℝ (off x) (off (e j))
def tick (j : Ix) := ‖off (e j)‖ ^ 2

theorem off_axis : off (e 0) = 0 := by ext i; simp [e]
theorem off_std (i : Fin 4) : off (e i.succ) = EuclideanSpace.single i 1 := by
  ext j; simp [e]

theorem hit_sum (x : E) : ∑ j, (hit x j)^2 = ‖off x‖^2 := by
  rw [Fin.sum_univ_succ]
  simp [hit,off_axis,off_std,EuclideanSpace.inner_single_right,EuclideanSpace.norm_sq_eq]

theorem tick_sum : ∑ j, tick j = 4 := by
  rw [Fin.sum_univ_succ]
  simp [tick,off_axis,off_std]

theorem radius_line (x : E) (j : Ix) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ‖off (x+r • e j)‖^2) (2*hit x j+2*tick j*t) t := by
  simp only [map_add,map_smul,norm_add_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  have d := hasDerivAt_id' t
  refine ((((d.mul_const (hit x j)).const_mul 2).const_add (‖off x‖^2)).add
    ((d.pow 2).mul_const (tick j))).congr_deriv ?_
  simp
  ring

end Ricci5.Outer
