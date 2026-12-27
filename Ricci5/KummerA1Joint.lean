import Ricci5.KummerA1Local
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Left derivatives of a smooth family with a compact parameter space -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : Set Y} {K : Set P} {f : Y → P → V} {z : Y} {w : P}


def Joint (D : Set Y) (K : Set P) (f : Y → P → V) :=
  ∀ z ∈ D, ∀ w ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (z,w)
def leftDiff (f : Y → P → V) (z : Y) (w : P) :=
  (fderiv ℝ (Function.uncurry f) (z,w)).comp (ContinuousLinearMap.inl ℝ Y P)

theorem Joint.dLeft (h : Joint D K f) : Joint D K (leftDiff f) :=
  fun _ j _ u => ((h _ j _ u).fderiv_right (m:=∞) (by simp)).clm_comp contDiffAt_const

theorem Joint.hasLeft (h : Joint D K f) (j : z ∈ D) (u : w ∈ K) :
    HasFDerivAt (fun y => f y w) (leftDiff f z w) z := by
  have g : HasFDerivAt (fun x => (x,w)) (ContinuousLinearMap.inl ℝ Y P) z :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const (𝕜:=ℝ) w z)
  exact ((h z j w u).differentiableAt (by simp)).hasFDerivAt.comp z g

theorem Joint.sectionRight (h : Joint D K f) (j : z ∈ D) (u : w ∈ K) :
    ContDiffAt ℝ ∞ (f z) w :=
  (h z j w u).comp w (contDiffAt_const.prodMk contDiffAt_id)

theorem Joint.cont (h : Joint D K f) (j : z ∈ D) : ContinuousOn (f z) K :=
  fun _ u => (h.sectionRight j u).continuousAt.continuousWithinAt

theorem Joint.contProd (h : Joint D K f) {U : Set Y} (j : U ⊆ D) :
    ContinuousOn (Function.uncurry f) (U ×ˢ K) :=
  fun _ e => (h _ (j e.1) _ e.2).continuousAt.continuousWithinAt

end Ricci5.Kummer.AxisChart
