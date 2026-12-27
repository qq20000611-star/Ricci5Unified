import Ricci5.KummerOuterQuadratic

/-! # An upper supporting Laplacian bound through the interface with a constant exterior -/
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

def cap (B : Cover) := (B.ι / 2)^2
def pen (B : Cover) := (cap B ^ 2)⁻¹
def depth (B : Cover) (x : E) := min ((B.radius.ρ x)^2) (cap B)
def poleValue (B : Cover) (x : E) := bubble (pen B) (depth B x)
def charge (B : Cover) := 8 * pen B + 1

theorem cap_pos (B : Cover) : 0 < cap B := sq_pos_of_pos (half_pos B.injective)
theorem pen_pos (B : Cover) : 0 < pen B := inv_pos.mpr (sq_pos_of_pos (cap_pos _))
theorem charge_pos (B : Cover) : 0 < charge B := by
  have := pen_pos B
  unfold charge
  positivity

theorem depth_pos (p : 0 < B.radius.ρ x) : 0 < depth B x :=
  lt_min (sq_pos_of_pos p) (cap_pos _)

theorem pole_pos' (p : 0 < B.radius.ρ x) : 0 < poleValue B x :=
  add_pos (inv_pos.mpr (depth_pos p)) (mul_pos (pen_pos _) (depth_pos p))

theorem bubble_min (B : Cover) (h : 0 < r) :
    bubble (pen B) (cap B) ≤ bubble (pen B) r := by
  have a := cap_pos B
  unfold bubble pen
  field_simp
  nlinarith [sq_nonneg (r - cap B)]

theorem support_le (B : Cover) (h : 0 < r) :
    bubble (pen B) (min r (cap B)) ≤ bubble (pen B) r := by
  rcases le_total r (cap B) with j|j
  · rw [min_eq_left j]
  rw [min_eq_right j]
  exact bubble_min _ h

theorem total_curvature (x : E) (p : off x ≠ 0) (c : ℝ) :
    ∑ j, curvature c (hit x j) (tick j) (‖off x‖^2) = 8*c := by
  have k : 0 < ‖off x‖ := norm_pos_iff.mpr p
  simp only [curvature,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,
    ← Finset.mul_sum,hit_sum,tick_sum]
  field_simp
  ring

structure UpperTest (B : Cover) (x : E) where
  φ : E → ℝ
  d : Ix → ℝ
  value : φ x = poleValue B x
  localBound : ∀ᶠ y in 𝓝 x, poleValue B y ≤ φ y
  second : ∀ j, Curves (fun t => φ (x+t • e j)) (d j)
  lap : ∑ j, d j < charge B

end Ricci5.Outer
