import Ricci5.KummerA1ODEEquation

/-! # Recovering the entire path from a primitive identity -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {A B V W : N → Scalar} {M L : N → N → Scalar} {F G : Scalar}
  {z y : Y} {S T R r a C : ℝ}


theorem system_point (m : ∀ i j, Smooth (cyl S T R) (M i j))
    (f : ∀ i, Smooth (cyl S T R) (A i)) (e : z ∈ cyl S T R) (i : N) (t : J) :
    system (alongMat M z) (alongVec A z) i t = prim (act M A i) (runAxis z t) := by
  rw [←system_end m f (run_in e t.prop),alongMat_short m e,alongVec_short f e,
    ←system_shrink,shrinkVec,shorten_eval,shorter_last]

theorem IntegralODE.path (q : IntegralODE (cyl S T R) M V A) (h : SmallODE S T R M)
    (v : ∀ i, Smooth (cyl S T R) (V i)) (f : ∀ i, Smooth (cyl S T R) (A i))
    (e : z ∈ cyl S T R) : paths M V z = alongVec A z := by
  apply (h.small _ e).eq_solution.mpr
  funext i
  apply ContinuousMap.ext
  intro t
  rw [Pi.add_apply,ContinuousMap.add_apply,alongVec_eq v e,alongVec_eq f e,system_point h.smooth f e]
  exact q i (run_in e t.prop)

theorem IntegralODE.axial (q : IntegralODE (cyl S T R) M V A)
    (g : ∀ i, Axial (cyl S T R) (V i)) (i : N) : Axial (cyl S T R) (A i) := by
  intro z e
  rw [Function.comp_apply,q i e,q i (axis_in e),Pi.add_apply,Pi.add_apply]
  exact congrArg₂ (· + ·) (g i e) (prim_axial _ _ e)

theorem IntegralODE.end (q : IntegralODE (cyl S T R) M V A) (h : SmallODE S T R M)
    (v : ∀ i, Smooth (cyl S T R) (V i)) (g : ∀ i, Axial (cyl S T R) (V i))
    (f : ∀ i, Smooth (cyl S T R) (A i)) (i : N) : EqOn (endpoint M V i) (A i) (cyl S T R) := by
  intro z j
  rw [endpoint,q.path h v f j,alongVec_end f j]
  exact (q.axial g i j).symm

end Ricci5.Kummer.AxisChart
