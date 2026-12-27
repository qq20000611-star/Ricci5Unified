import Ricci5.KummerDivisionLocal

/-! # Differentiating a local smooth family under a fixed interval integral -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Division

open MeasureTheory Metric
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : E} {t : ℝ} {f : E × ℝ → V}

variable [FiniteDimensional ℝ E]

def average (f : E × ℝ → V) (x : E) := ∫ t in unit, f (x,t)

omit [FiniteDimensional ℝ E] in
theorem near (h : ∀ t ∈ unit, ContDiffAt ℝ 1 f (x,t)) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ unit, ContDiffAt ℝ 1 f (y,t) :=
  tube fun t m => (h t m).eventually (by simp)

theorem derivative (h : ∀ t ∈ unit, ContDiffAt ℝ 1 f (x,t)) :
    HasFDerivAt (average f) (average (diff f) x) x := by
  have c := near h
  have d {y : E} {t : ℝ} (b : ContDiffAt ℝ 1 f (y,t)) : ContinuousAt (diff f) (y,t) :=
    (smooth (n:=0) (by simpa)).continuousAt
  obtain ⟨r,e,b⟩ := nhds_basis_closedBall.mem_iff.mp c
  obtain ⟨C,k⟩ := ((isCompact_closedBall x r).prod (show IsCompact unit from isCompact_Icc)).exists_bound_of_continuousOn
    (f:=diff f) (fun z m => (d (b m.1 _ m.2)).continuousWithinAt)
  have g := (continuous (fun t m => (h t m).continuousAt)).integrableOn_compact
    (μ:=volume) isCompact_Icc
  have w := (continuous (fun t m => d (h t m))).integrableOn_compact
    (μ:=volume) isCompact_Icc
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun y t => f (y,t)) (F':=fun y t => diff f (y,t)) (bound:=fun _ => C)
    (closedBall_mem_nhds x e) _ g w.aestronglyMeasurable _ (integrable_const _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t l y v
    exact has ((b v t l).differentiableAt one_ne_zero)
  · filter_upwards [c] with y l
    exact ((continuous (fun t m => (l t m).continuousAt)).integrableOn_compact
      (μ:=volume) isCompact_Icc).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t l y v
    exact k (y,t) ⟨v,l⟩

end Ricci5.Division
