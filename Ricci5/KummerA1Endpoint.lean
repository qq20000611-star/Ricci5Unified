import Ricci5.KummerA1RestrictPath

/-! # Evaluation of the parameter-dependent Volterra solution -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {A B V W : N → Scalar} {M L : N → N → Scalar} {F G : Scalar}
  {z y : Y} {S T R r a C : ℝ}


def paths (M : N → N → Scalar) (V : N → Scalar) (z : Y) : VecPath :=
  solution (alongMat M z) (alongVec V z)

def endpoint (M : N → N → Scalar) (V : N → Scalar) (i : N) : Scalar :=
  fun z => paths M V z i last

theorem SmallODE.smooth_paths (h : SmallODE S T R M) (v : ∀ i, Smooth (cyl S T R) (V i))
    (e : z ∈ cyl S T R) : ContDiffAt ℝ ∞ (paths M V) z :=
  smooth_solution (h.small _ e) (alongMat_smooth h.smooth e) (alongVec_smooth v e)

theorem SmallODE.smooth_end (h : SmallODE S T R M) (v : ∀ i, Smooth (cyl S T R) (V i))
    (i : N) : Smooth (cyl S T R) (endpoint M V i) := by
  intro z e
  have l := contDiffAt_pi.mp (h.smooth_paths v e) i
  let E : Track →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ last
  have q : ContDiff ℝ ∞ E := @ContinuousLinearMap.contDiff ℝ Track ℝ _ _ _ _ _ ∞ E
  exact q.contDiffAt.comp z l

theorem SmallODE.initial_part (h : SmallODE S T R M) (v : ∀ i, Smooth (cyl S T R) (V i))
    (e : z ∈ cyl S T R) (t : J) :
    paths M V (runAxis z t) = shrinkVec t (paths M V z) := by
  unfold paths
  rw [alongMat_short h.smooth e,alongVec_short v e]
  exact solution_shrink (h.small _ e) _ _ (by
    rw [←alongMat_short h.smooth e]; exact h.small _ (run_in e t.prop))

theorem SmallODE.along_solution (h : SmallODE S T R M) (v : ∀ i, Smooth (cyl S T R) (V i))
    (e : z ∈ cyl S T R) (i : N) (t : J) :
    endpoint M V i (runAxis z t) = paths M V z i t := by
  simp [endpoint,h.initial_part v e,shrinkVec,shorten_eval]

theorem SmallODE.end_axial (h : SmallODE S T R M) (v : ∀ i, Smooth (cyl S T R) (V i))
    (i : N) : Axial (cyl S T R) (endpoint M V i) := by
  intro z e
  simpa [Function.comp_def,last] using! (h.along_solution v e i last).symm

end Ricci5.Kummer.AxisChart
