import Ricci5.KummerDivisionAverage
import Ricci5.KummerB4Average

/-! # Smooth parameter averages and the divided difference at zero -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Division

open MeasureTheory Metric
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : E} {t : ℝ} {f : E × ℝ → V}

variable [FiniteDimensional ℝ E]

theorem regular (h : ∀ t ∈ unit, ContDiffAt ℝ ∞ f (x,t)) :
    ContDiffAt ℝ ∞ (average f) x := by
  apply contDiffAt_infty.mpr
  intro n
  induction n generalizing V with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    have u := near (f:=f) (x:=x) fun t m => (h t m).of_le (by simp)
    exact ⟨_,u,fun _ z => (derivative z).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    have u := near (f:=f) (x:=x) fun t m => (h t m).of_le (by simp)
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨average (diff f),⟨_,u,fun _ m => derivative m⟩,?_⟩
    exact ih fun t m => smooth (by simpa using h t m)

def kernel (f : E × ℝ → V) (z : (E × ℝ) × ℝ) :=
  fderiv ℝ f (z.1.1,z.2*z.1.2) (0,1)
def split (f : E × ℝ → V) := average (kernel f)

theorem smooth_split (h : ContDiffAt ℝ ∞ f (x,0)) :
    ContDiffAt ℝ ∞ (split f) (x,0) := by
  apply regular
  intro s _
  have g : ContDiffAt ℝ ∞ (fun z : (E × ℝ) × ℝ => (z.1.1,z.2*z.1.2)) ((x,0),s) := by fun_prop
  exact (ContDiffAt.comp _ (f:=fun z : (E × ℝ) × ℝ => (z.1.1,z.2*z.1.2))
    (g:=fderiv ℝ f) (by simpa using h.fderiv_right (m:=∞) (by simp)) g).clm_apply contDiffAt_const

omit [FiniteDimensional ℝ E] in
theorem split_at [CompleteSpace V] (f : E × ℝ → V) (x : E) :
    split f (x,0) = fderiv ℝ f (x,0) (0,1) := by
  simp [split,average,unit,kernel]

end Ricci5.Division
