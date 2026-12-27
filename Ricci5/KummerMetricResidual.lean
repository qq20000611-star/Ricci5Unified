import Ricci5.KummerPhysicalSolver
import Ricci5.KummerRoughDifferenceBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Test the unperturbed solution in a second metric on the same
normalized chart. The residual uses the actual rough Laplacian of
that metric and the original right-hand side. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric
open Schauder.SecondOrder

open LocalMetric LocalMetric.ShiftedSlice Schauder
set_option synthInstance.maxSize 4096
local instance residualJet1 : NormedAddCommGroup FullJet := inferInstance
local instance residualJet2 : NormedSpace ℝ FullJet := inferInstance
local instance residualJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance residualJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

namespace PhysicalSolver
variable {P : BackgroundScale} {ν α δ B s ε : ℝ} (L : PhysicalSolver P ν α δ B)

theorem metric_residual (ha : 0 < α) (hb : α < 1) (hδ : δ ≤ 1)
    (hs : 0 < s) (lt : s < δ) (f : TestSource P ν α) (y : Resolved)
    (m : SecondOrder.MetricField) (j : I) (he : 0 ≤ ε) :
    let p := L.patch y
    let S := closedBall p.center s
    let a := fun x => roughCLM m 1 j x - roughCLM (p.metric P) 1 j x
    (∀ x ∈ S, RegularAt m x) →
    (∀ x ∈ S, ‖a x‖ ≤ ε) →
    (∀ x ∈ S, ∀ z ∈ S, ‖a x - a z‖ ≤ ε * dist x z ^ α) →
    Box S s α (fun x =>
      roughOne m (p.read P ν (WeightedC2.toForm (L.solve f))) x j -
      p.read P (ν+2) (TestSource.toForm f) x j) (4 * ε * (B * ‖f‖)) := by
  intro p S a hm e d
  have sol := (L.solve_iff f _).mpr rfl
  have b := ((WeightedC2.norm_le_iff (L.solve f)).mp
    (L.solve.le_of_opNorm_le L.norm_le f)).localBound y s lt
  have reg (x : E) (hx : x ∈ S) : RegularAt (p.metric P) x :=
    (sol.valid y).regular (closedBall_subset_closedBall lt.le hx)
  have est := OnBall.rough_difference_box b hs (lt.le.trans hδ) ha hb hm reg j he e d
  apply est.of_eqOn
  intro x hx
  exact congrArg (fun z : E => roughOne m (p.read P ν (WeightedC2.toForm (L.solve f))) x j - z j)
    (sol.equation y x (closedBall_subset_ball lt hx))

end PhysicalSolver
end Ricci5.Kummer.RealGeometry
