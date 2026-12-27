import Ricci5.KummerA1Endpoint

/-! # Equivalence with the oriented primitive equation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {A B V W : N → Scalar} {M L : N → N → Scalar} {F G : Scalar}
  {z y : Y} {S T R r a C : ℝ}


def act (M : N → N → Scalar) (A : N → Scalar) (i : N) : Scalar :=
  fun z => ∑ j, M i j z * A j z

def IntegralODE (D : Set Y) (M : N → N → Scalar) (V A : N → Scalar) :=
  ∀ i, EqOn (A i) (V i + prim (act M A i)) D

theorem smooth_act {D : Set Y} (m : ∀ i j, Smooth D (M i j)) (f : ∀ i, Smooth D (A i))
    (i : N) : Smooth D (act M A i) :=
  smooth_sum Finset.univ (fun j _ => (m i j).mul (f j))

theorem reg_act {D : Set Y} [OpenD D] {k : ℕ}
    (m : ∀ i j, Reg D a k (M i j)) (f : ∀ i, Reg D a k (A i))
    (i : N) : Reg D a k (act M A i) :=
  reg_sum (fun j => (m i j).mul (f j))

theorem system_end (m : ∀ i j, Smooth (cyl S T R) (M i j))
    (f : ∀ i, Smooth (cyl S T R) (A i)) (e : z ∈ cyl S T R) (i : N) :
    system (alongMat M z) (alongVec A z) i last = prim (act M A i) z := by
  rw [system_eval,volterra_end,prim,Pi.mul_apply,meanAxis,←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc (fun t d => ?_)
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,alongMat_eq m e,alongVec_eq f e,
    clip_eq d,act,Finset.mul_sum,mul_assoc]

theorem SmallODE.integral (h : SmallODE S T R M) (v : ∀ i, Smooth (cyl S T R) (V i))
    (p : ∀ i, Axial (cyl S T R) (V i)) :
    IntegralODE (cyl S T R) M V (endpoint M V) := by
  intro i z e
  have u : alongVec (endpoint M V) z = paths M V z := by
    funext j
    exact ContinuousMap.ext fun t =>
      (alongVec_eq (h.smooth_end v) e j t).trans (h.along_solution v e j t)
  have l : paths M V z = alongVec V z + system (alongMat M z) (paths M V z) :=
    (h.small _ e).integral _
  rw [endpoint,l,Pi.add_apply,ContinuousMap.add_apply,alongVec_end v e,←u,
    system_end h.smooth (h.smooth_end v) e]
  exact congrArg (· + _) (p i e).symm

end Ricci5.Kummer.AxisChart
