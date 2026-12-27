import Ricci5.KummerA2Reduced
import Ricci5.KummerA2RoughSolution

/-! # The remainder solves the equation with the corrected forcing -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

theorem P_add (V W : Tower) : P (V+W) = P V + P W := by
  funext z
  simp only [P,Pi.add_apply,Finset.sum_add_distrib]
  abel
theorem P_sub (V W : Tower) : P (V-W) = P V - P W := by
  funext z
  simp only [P,Pi.sub_apply,Finset.sum_sub_distrib]
  abel

def rest (r : Radius) (B : ℝ) (F : Field) := roughJet B F - whitney r B F

theorem rest_P (r B F) : P (rest r B F) = reduced r B F := by
  rw [rest,P_sub,rough_P]; rfl
theorem rest_dt (r B F) :
    rest r B F dt = reduced r B F + trace₅ (rest r B F) := by
  funext z
  exact sub_eq_iff_eq_add.mp (congrFun (rest_P r B F) z)

variable {r : Radius} {T a θ M B : ℝ} {F : Field} {z : Y}

namespace Weighted
variable (f : Weighted r T a θ M F) (d : 0 < B)
include f d

theorem rest_solves (k : T ≤ B^2) : Solves T (rest r B F) (reduced r B F) := by
  refine ⟨(f.rough.jets d k).sub
    ((f.rebuild d).jets.restrict (subset_univ _) (by decide)),?_,
    fun _ _ => congrFun (rest_P _ _ _) _⟩
  intro x
  simp only [rest,Pi.sub_apply,rough_empty,f.rough.at_zero d [] (z:=(0,x)) le_rfl,
    whitney_past r f.rough.past d (z:=(0,x)) le_rfl,sub_zero]

theorem rest_axis (u : z ∈ r.axis) (t : z.1 ≤ B^2) (w : Word) :
    rest r B F w z = 0 := by
  by_cases j : w = dt
  · subst w
    rw [rest_dt,Pi.add_apply,reduced,Pi.sub_apply,f.zero u,f.op_zero d t u,sub_zero,
      zero_add,trace₅]
    apply Finset.sum_eq_zero
    intro i _
    rw [rest,Pi.sub_apply,Pi.sub_apply,rough_space _ _ (second_space i),
      f.axis_agreement d u,sub_self]
  simp only [rest,Pi.sub_apply,roughJet,ite_eq_right j,f.axis_agreement d u,sub_self]
end Weighted

end Ricci5.Kummer.AxisHeat
