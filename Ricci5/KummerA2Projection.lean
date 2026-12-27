import Ricci5.KummerA2NormalSign

/-! # Orthogonal projection onto the four-dimensional normal factor -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def normalPart (x : E) := x - axisPt (x 0)
@[simp] theorem axis_add (a b : ℝ) : axisPt (a+b) = axisPt a + axisPt b :=
  add_smul _ _ _
@[simp] theorem axis_sub (a b : ℝ) : axisPt (a-b) = axisPt a - axisPt b :=
  sub_smul _ _ _
@[simp] theorem axis_zero : axisPt 0 = 0 := zero_smul _ _
@[simp] theorem axis_norm (a : ℝ) : ‖axisPt a‖ = |a| := by
  rw [axisPt,norm_smul,norm_e,mul_one,Real.norm_eq_abs]

theorem normal_apply (x : E) (i : Ix) :
    normalPart x i = if i=0 then 0 else x i := by
  by_cases v : i=0
  · subst i; simp [normalPart,axisPt,e]
  simp [normalPart,axisPt,e,v]

@[simp] theorem normal_axis (u : ℝ) : normalPart (axisPt u) = 0 := by
  simp [normalPart,axisPt,e]
@[simp] theorem normal_zero : normalPart 0 = 0 := by simp [normalPart]
@[simp] theorem normal_add (x y : E) :
    normalPart (x+y) = normalPart x + normalPart y := by
  ext i; simp [normal_apply]; split <;> simp
@[simp] theorem normal_sub (x y : E) :
    normalPart (x-y) = normalPart x - normalPart y := by
  ext i; simp [normal_apply]; split <;> simp
@[simp] theorem normal_neg (x : E) :
    normalPart (-x) = -normalPart x := by
  ext i; simp [normal_apply]; split <;> simp
@[simp] theorem normal_invert (x : E) :
    normalPart (reflect x) = -normalPart x := by
  ext i; by_cases j : i=0 <;> simp [normal_apply,reflectSign,j]

theorem normal_norm (x : E) : ‖normalPart x‖ ≤ ‖x‖ := by
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2 x]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum (fun i _ => by rw [normal_apply]; split <;> simp [sq_nonneg])

theorem normal_dist (x y : E) : dist (normalPart x) (normalPart y) ≤ ‖x-y‖ := by
  rw [dist_eq_norm,←normal_sub]; exact normal_norm _

theorem same_normal {x y : E} (j : normalPart x = normalPart y) :
    ∃ u, x = axisPt u + y := by
  refine ⟨x 0 - y 0,?_⟩
  rw [axis_sub]
  unfold normalPart at j
  calc
    x = x - axisPt (x 0) + axisPt (x 0) := by abel
    _ = _ := by rw [j]; abel

end Ricci5.Kummer.AxisHeat
