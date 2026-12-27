import Ricci5.KummerA2OperatorDecay
import Ricci5.KummerA2OperatorJet
import Ricci5.KummerA2Taylor

/-! # Decay of the spatial derivatives, obtained by a finite difference at the radius -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def gradCost (B θ : ℝ) := 128 * operatorCost θ + 6 * whitneyCost B θ
theorem gradCost_pos (B : ℝ) {θ : ℝ} (p : Fraction θ) : 0 < gradCost B θ :=
  add_pos (mul_pos (by norm_num) (operatorCost_pos p))
    (mul_pos (by norm_num) (whitneyCost_pos B p))

variable {r : Radius} {T a θ M B h : ℝ} {F : Field} {z : Y}

namespace Weighted
variable (f : Weighted r T a θ M F) (d : 0 < B)
include f d

theorem op_near (t : z.1 ≤ B^2) (p : 0 < h) (x : r.ρ z.2 ≤ 8*h) :
    |P (whitney r B F) z| ≤ operatorCost θ * M * (64*h^(1+θ)) :=
  (f.op_decay d t).trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (r.nn _) x f.exp.source.le).trans (eight_bound f.exp.theta.two.le p))
    (mul_nonneg (operatorCost_pos f.exp.theta).le f.nn))

theorem grad_near (t : z.1 ≤ B^2) (p : 0 < h) (x : r.ρ z.2 ≤ 4*h) (i : Ix) :
    |gradientP (whitney r B F) i z| ≤ gradCost B θ * M * h^θ := by
  have g := f.rebuild d
  have l := (g.jets.derivativeP i z.1 trivial).interp
    (operator_osc g.estimates i) p z.2
  have y := r.shift (close_step i (u:=h) (abs_of_pos p).le z.1 z.2)
  simp only at y
  rw [Prod.mk.eta] at l
  have u := f.op_near (z:=(z.1,z.2+h • e i)) d t p (by simp only; linarith)
  have v := f.op_near d t p (show r.ρ z.2 ≤ 8*h by linarith)
  apply le_of_mul_le_mul_left _ p
  rw [Real.rpow_add p,Real.rpow_one] at u v
  unfold gradCost
  linarith

theorem grad_zero (t : z.1 ≤ B^2) (x : z ∈ r.axis) (i : Ix) :
    gradientP (whitney r B F) i z = 0 := by
  by_contra j
  obtain ⟨h,p,u⟩ := small_modulus f.exp.theta.pos (gradCost B θ*M) (abs_pos.mpr j)
  exact not_lt.mpr (f.grad_near d t p (by rw [show r.ρ z.2=0 from x]; positivity) i) u
end Weighted

end Ricci5.Kummer.AxisHeat
