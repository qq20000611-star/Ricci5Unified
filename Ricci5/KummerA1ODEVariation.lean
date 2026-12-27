import Ricci5.KummerA1ODEHolder
import Ricci5.KummerA1AxisIntegral

/-! # The forced equation for the time derivative of a parallel column -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {A B V W : N → Scalar} {M L : N → N → Scalar} {F G : Scalar}
  {z y : Y} {S T R r a C : ℝ}


def vecD (A : N → Scalar) := fun i => Dt (A i)
def matD (M : N → N → Scalar) := fun i j => Dt (M i j)
def variation (M : N → N → Scalar) (V A : N → Scalar) :=
  fun i => Dt (V i) + prim (act (matD M) A i)

theorem prim_add (f : Smooth (cyl S T R) F) (g : Smooth (cyl S T R) G)
    (e : z ∈ cyl S T R) :
    prim (F+G) z = prim F z + prim G z := by
  simp only [prim,Pi.mul_apply,meanAxis,Pi.add_apply,
    integral_add (f.run.integrable isCompact_Icc e) (g.run.integrable isCompact_Icc e),mul_add]

theorem prim_congr (h : EqOn F G (cyl S T R)) (e : z ∈ cyl S T R) :
    prim F z = prim G z := by
  apply congrArg (sp 0 z * ·)
  exact setIntegral_congr_fun measurableSet_Icc (fun _ j => h (run_in e j))

theorem act_dt {D : Set Y} (m : ∀ i j, Smooth D (M i j)) (f : ∀ i, Smooth D (A i))
    (i : N) :
    EqOn (Dt (act M A i)) (act (matD M) A i + act M (vecD A) i) D := by
  intro z e
  have g := pd_sum Finset.univ (fun j _ => (m i j).mul (f j)) none e
  refine g.trans ?_
  simp only [fun j => (m i j).pmul (f j) none e,Pi.add_apply,Pi.mul_apply,
    Finset.sum_add_distrib,act,matD,vecD,Dt]

theorem IntegralODE.differentiate (q : IntegralODE (cyl S T R) M V A)
    (m : ∀ i j, Smooth (cyl S T R) (M i j)) (f : ∀ i, Smooth (cyl S T R) (A i))
    (v : ∀ i, Smooth (cyl S T R) (V i)) :
    IntegralODE (cyl S T R) M (variation M V A) (vecD A) := by
  intro i z e
  have l := smooth_act m f i
  have r : Smooth (cyl S T R) (act (matD M) A i) :=
    smooth_act (fun i j => (m i j).partial none) f i
  have b : Smooth (cyl S T R) (act M (vecD A) i) :=
    smooth_act m (fun j => (f j).partial none) i
  rw [vecD,Dt,pd_congr (q i) none e,(v i).padd l.prim _ e,Pi.add_apply,
    show pd none (prim (act M A i)) z = _ from l.prim_dt e,prim_congr (act_dt m f i) e,prim_add r b e,←add_assoc]
  rfl

end Ricci5.Kummer.AxisChart
