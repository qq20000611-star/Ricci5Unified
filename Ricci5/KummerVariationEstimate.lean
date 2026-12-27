import Ricci5.KummerNearbyVariation
import Ricci5.KummerVariationBound

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A bound on the first variation of the inverse and the equation
for the derivative of a solution on each full open patch. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice Schauder Schauder.SecondOrder

namespace MetricVariation

variable {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ B t : ℝ} {m : ℝ → ChartMetrics} {d : JetRows}
    {T : ℝ → TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ}
    {D : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α}
    (h : MetricVariation P p ν α δ B m d t T D)

section
set_option synthInstance.maxSize 4096
local instance variationEstimateJet1 : NormedAddCommGroup FullJet := inferInstance
local instance variationEstimateJet2 : NormedSpace ℝ FullJet := inferInstance
local instance variationEstimateJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance variationEstimateJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

include h in
theorem inverse_estimate {s C M : ℝ} (cmp : PatchComparison P p ν α s C)
    (hc : 0 ≤ C) (hs : 0 < s) (lt : s < δ) (le : s ≤ 1)
    (ha : 0 < α) (hb : α < 1) (hm : 0 ≤ M)
    (size : ∀ y j, ∀ x ∈ closedBall (p y).center s, ‖d y j x‖ ≤ M)
    (osc : ∀ y j, ∀ x ∈ closedBall (p y).center s, ∀ z ∈ closedBall (p y).center s,
      ‖d y j x - d y j z‖ ≤ M * dist x z ^ α) :
    ‖deriv T t‖ ≤ 16*B^2*C*M := by
  have b := h.solves.self_of_nhds.1
  have a := h.action.bound cmp hc hs lt le ha hb hm size osc
  rw [h.derivative.deriv, norm_neg, show 16*B^2*C*M = (2*B)*(4*C*M*(2*B)) by ring]
  exact ((T t).opNorm_comp_le _).trans
    (mul_le_mul b ((D.opNorm_comp_le _).trans
      (mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)))
      (norm_nonneg _) ((norm_nonneg _).trans b))

end

include h in
theorem solution_local {f : ℝ → TestSource P ν α} {f' : TestSource P ν α}
    (hf : HasDerivAt f f' t) :
    let u := T t (f t)
    let v := deriv (fun a => T a (f a)) t
    ∀ y, ∀ x ∈ ball (p y).center δ,
      roughOne (m t y) ((p y).read P ν (WeightedC2.toForm v)) x =
        (p y).read P (ν+2) (TestSource.toForm f') x -
          jetAction P p ν d (WeightedC2.toForm u) y x := by
  intro u v y x hx
  have eq := (h.solution_equation hf).2.1 y x hx
  rw [map_sub, SchauderPatch.read_sub, Pi.sub_apply, h.action _ y x hx] at eq
  exact eq

end MetricVariation
end Ricci5.Kummer.RealGeometry
