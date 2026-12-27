import Ricci5.KummerA1SmallODE

/-! # Restriction of a solution to the initial part of its axial segment -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {A B V W : N → Scalar} {M L : N → N → Scalar} {F G : Scalar}
  {z y : Y} {S T R r a C : ℝ}


def shrinkVec (t : J) (v : VecPath) : VecPath := fun i => shorten t (v i)
def shrinkMat (t : J) (L : CoeffPath) : CoeffPath := fun i j => (t:ℝ) • shorten t (L i j)

theorem system_shrink (t : J) (L : CoeffPath) (v : VecPath) :
    shrinkVec t (system L v) = system (shrinkMat t L) (shrinkVec t v) := by
  funext i
  apply ContinuousMap.ext
  intro s
  rw [shrinkVec,shorten_eval,system_eval,volterra_shorten,system_eval]
  have h : ∑ j, shrinkMat t L i j * shrinkVec t v j =
      (t:ℝ) • shorten t (∑ j, L i j * v j) := by
    apply ContinuousMap.ext
    intro u
    simp [shrinkMat,shrinkVec,shorten_eval,ContinuousMap.sum_apply,Finset.mul_sum]
  rw [h,map_smul]
  rfl

theorem solution_shrink {L : CoeffPath} (h : SmallPath L) (v : VecPath) (t : J)
    (b : SmallPath (shrinkMat t L)) :
    solution (shrinkMat t L) (shrinkVec t v) = shrinkVec t (solution L v) := by
  rw [b.eq_solution,←system_shrink]
  exact congrArg (shrinkVec t) (h.integral v)

theorem run_short (z : Y) (t s : J) :
    runAxis (runAxis z t) s = runAxis z (shorter t s) := by
  simp [runAxis,shorter,mul_assoc]

theorem alongVec_short (f : ∀ i, Smooth (cyl S T R) (V i)) (e : z ∈ cyl S T R) (t : J) :
    alongVec V (runAxis z t) = shrinkVec t (alongVec V z) := by
  funext i
  apply ContinuousMap.ext
  intro s
  rw [shrinkVec,shorten_eval,alongVec_eq f (run_in e t.prop),alongVec_eq f e,run_short]

theorem alongMat_short (f : ∀ i j, Smooth (cyl S T R) (M i j)) (e : z ∈ cyl S T R) (t : J) :
    alongMat M (runAxis z t) = shrinkMat t (alongMat M z) := by
  funext i j
  apply ContinuousMap.ext
  intro s
  rw [shrinkMat,ContinuousMap.smul_apply,shorten_eval,alongMat_eq f (run_in e t.prop),
    alongMat_eq f e,run_short]
  rw [runAxis,pin_sp,smul_eq_mul]
  ring

end Ricci5.Kummer.AxisChart
