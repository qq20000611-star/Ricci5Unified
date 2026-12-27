import Ricci5.KummerMetricDerivative

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Operator bound for a metric variation represented on a common inner
ball. The row bounds use the unscaled Hölder seminorm. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

set_option synthInstance.maxSize 4096
local instance variationJet1 : NormedAddCommGroup FullJet := inferInstance
local instance variationJet2 : NormedSpace ℝ FullJet := inferInstance
local instance variationJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance variationJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 1000000 in
theorem RepresentsVariation.bound {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ s C M : ℝ} {d : JetRows} {D : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α}
    (h : RepresentsVariation P p ν α δ d D) (cmp : PatchComparison P p ν α s C)
    (hc : 0 ≤ C) (hs : 0 < s) (lt : s < δ) (le : s ≤ 1)
    (ha : 0 < α) (hb : α < 1) (hm : 0 ≤ M)
    (size : ∀ y j, ∀ x ∈ closedBall (p y).center s, ‖d y j x‖ ≤ M)
    (osc : ∀ y j, ∀ x ∈ closedBall (p y).center s, ∀ z ∈ closedBall (p y).center s,
      ‖d y j x - d y j z‖ ≤ M * dist x z ^ α) :
    ‖D‖ ≤ 4*C*M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [TestSource.norm_le_iff,show 4*C*M*‖u‖ = C * (2*M*(2*‖u‖)) by ring]
  apply cmp (by positivity)
  intro y j
  obtain ⟨g0,g1⟩ := (u.bound.localBound y s lt).fullJet_holder_bound hs le ha hb
  have b := jet_product (Z:=FullJet) (a:=d y j) (M:=2*‖u‖)
    (g:=fullJet ((p y).read P ν (WeightedC2.toForm u)))
    hs le ha (by positivity) hm (size y j) (osc y j) g0 g1
  apply b.of_eqOn
  intro x hx
  exact congrFun (h u y x (closedBall_subset_ball lt hx)).symm j

end Ricci5.Kummer.RealGeometry
