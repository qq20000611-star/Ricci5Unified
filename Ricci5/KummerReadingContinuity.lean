import Ricci5.KummerWeightedJetReading
import Ricci5.KummerRoughDifferenceBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On the open chart the full second-jet evaluator is continuous in
operator norm. Take the holder estimate on a slightly larger closed ball. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial
set_option synthInstance.maxSize 8192
local instance rcj1 : NormedAddCommGroup FullJet := inferInstance
local instance rcj2 : NormedSpace ℝ FullJet := inferInstance

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ : ℝ}

set_option maxHeartbeats 2500000 in
theorem continuous_jet_reading (hd : 0 < δ) (le : δ ≤ 1/4)
    (ha : 0 < α) (hb : α < 1) (y : Resolved) :
    ∃ J : E → WeightedC2 P p ν α δ →L[ℝ] FullJet, ContinuousOn J (ball (p y).center δ) ∧
    ∀ x ∈ ball (p y).center δ, ∀ w, J x w = fullJet (weightedRead y w) x := by
  classical
  let o := (p y).center
  have give (x : E) : ∃ j : WeightedC2 P p ν α δ →L[ℝ] FullJet, x ∈ ball o δ →
      ∀ w, j w = fullJet (weightedRead y w) x := by
    by_cases hx : x ∈ ball o δ
    · obtain ⟨j,e⟩ := (weighted_jet_reading (P:=P) (p:=p) (ν:=ν) (α:=α) hd y).linear x hx
      exact ⟨j,fun _ w => (e w).symm⟩
    · exact ⟨0,fun a => (hx a).elim⟩
  choose J eq using give
  refine ⟨J,?_,eq⟩
  intro x hx
  obtain ⟨s,hs,hs'⟩ := exists_between (mem_ball.mp hx)
  have sp : 0 < s := dist_nonneg.trans_lt hs
  have hx' : x ∈ ball o s := mem_ball.mpr hs
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff']
  intro ε he
  have hc : Continuous (fun z : E => 2 * dist z x ^ α) :=
    continuous_const.mul ((Real.continuous_rpow_const ha.le).comp (continuous_id.dist continuous_const))
  have less : ∀ᶠ z in 𝓝 x, 2 * dist z x ^ α < ε :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa [Real.zero_rpow ha.ne'] using he)
  filter_upwards [isOpen_ball.mem_nhds hx',less] with z hz hit
  refine lt_of_le_of_lt (le_of_eq_of_le (dist_eq_norm (J z) (J x)) ?_) hit
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  have b : OnBall (weightedRead y w) o s α ‖w‖ := w.bound.localBound y s hs'
  have bd := (b.fullJet_holder_bound sp (by linarith) ha hb).2 z
    (ball_subset_closedBall hz) x (ball_subset_closedBall hx')
  rw [hw,mul_one] at bd
  change ‖J z w - J x w‖ ≤ _
  rw [eq z (ball_subset_ball hs'.le hz),eq x hx]
  exact bd

end Ricci5.Kummer.RealGeometry
