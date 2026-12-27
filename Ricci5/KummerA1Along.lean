import Ricci5.KummerA1SolutionStability
import Ricci5.KummerA1AxisBounds

/-! # Lifting fields along an axial segment to vector and matrix paths -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {A B V W : N → Scalar} {M L : N → N → Scalar} {F G : Scalar}
  {z y : Y} {S T R r a C : ℝ}


def along (F : Scalar) (z : Y) : Track := asPath unitSeg (fun y t => F (runAxis y t)) z
def alongVec (A : N → Scalar) (z : Y) : VecPath := fun i => along (A i) z
def alongMat (M : N → N → Scalar) (z : Y) : CoeffPath :=
  fun i j => (sp 0 z) • along (M i j) z

theorem along_eq (f : Smooth (cyl S T R) F) (p : z ∈ cyl S T R) (t : J) :
    along F z t = F (runAxis z t) := f.run.path_spec p t

theorem along_smooth (f : Smooth (cyl S T R) F) (p : z ∈ cyl S T R) :
    ContDiffAt ℝ ∞ (along F) z := by
  let : CompactSpace unitSeg := isCompact_iff_compactSpace.mp isCompact_Icc
  exact f.run.path_smooth p

theorem alongVec_smooth (f : ∀ i, Smooth (cyl S T R) (A i)) (p : z ∈ cyl S T R) :
    ContDiffAt ℝ ∞ (alongVec A) z := contDiffAt_pi.mpr fun i => along_smooth (f i) p

theorem alongMat_smooth (f : ∀ i j, Smooth (cyl S T R) (M i j)) (p : z ∈ cyl S T R) :
    ContDiffAt ℝ ∞ (alongMat M) z := contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
  (sp_smooth 0).contDiffAt.smul (along_smooth (f i j) p)

theorem alongMat_eq (f : ∀ i j, Smooth (cyl S T R) (M i j)) (p : z ∈ cyl S T R)
    (i j : N) (t : J) :
    alongMat M z i j t = sp 0 z * M i j (runAxis z t) := by
  simp [alongMat,along_eq (f i j) p]

theorem alongVec_eq (f : ∀ i, Smooth (cyl S T R) (A i)) (p : z ∈ cyl S T R)
    (i : N) (t : J) :
    alongVec A z i t = A i (runAxis z t) := along_eq (f i) p t

theorem alongVec_end (f : ∀ i, Smooth (cyl S T R) (A i)) (p : z ∈ cyl S T R)
    (i : N) : alongVec A z i last = A i (axis z) := by
  rw [alongVec_eq f p]; exact congrArg _ (run_one _)

theorem along_bound (f : Smooth (cyl S T R) F) (h : Bdd (cyl S T R) F C)
    (c : 0 ≤ C) (p : z ∈ cyl S T R) : ‖along F z‖ ≤ C := by
  apply (ContinuousMap.norm_le _ c).mpr
  intro t
  rw [along_eq f p,Real.norm_eq_abs]
  exact h _ (run_in p t.prop)

end Ricci5.Kummer.AxisChart
