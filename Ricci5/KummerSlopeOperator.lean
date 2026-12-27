import Ricci5.KummerSlopeFields
import Ricci5.KummerSlopeCauchy
import Ricci5.KummerTestComplete

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A common chartwise expansion gives a Cauchy family of difference
quotients in the norm of operators between the two geometric spaces.
This step does not require the candidate derivative to represent a
global form a priori. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

namespace SlopeBound
variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ s C a b t : ℝ}
    {U V : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α}
    {A : ℝ → WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α}
    {d : JetRows} {q : ℝ → ℝ}

theorem difference (h : SlopeBound P p ν α δ s a U d)
    (k : SlopeBound P p ν α δ s b V d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (hc : 0 ≤ C) (cmp : PatchComparison P p ν α s C) :
    ‖U-V‖ ≤ 4*C*a + 4*C*b := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [sub_apply,TestSource.norm_le_iff,map_sub,
    show (4*C*a+4*C*b)*‖u‖ = C * (4*a*‖u‖ + 4*b*‖u‖) by ring]
  apply cmp (by positivity)
  intro y j
  rw [SchauderPatch.read_sub]
  exact (h u y j).sub_common (k u y j) hs

theorem derivative (hs : 0 ≤ s) (hc : 0 ≤ C) (cmp : PatchComparison P p ν α s C)
    (hq : Tendsto q (𝓝[≠] t) (𝓝 0))
    (h : ∀ᶠ a in 𝓝[≠] t, 0 ≤ q a ∧ SlopeBound P p ν α δ s (q a) (slope A t a) d) :
    ∃ D, HasDerivAt A D t := by
  have lim : Tendsto (fun a => 4*C*q a) (𝓝[≠] t) (𝓝 0) := by
    simpa only [mul_zero] using hq.const_mul (4*C)
  apply hasDerivAt_of_slope_bound lim
  refine ⟨{a | 0 ≤ q a ∧ SlopeBound P p ν α δ s (q a) (slope A t a) d},h,?_⟩
  intro a ha b hb
  exact ha.2.difference hb.2 ha.1 hb.1 hs hc cmp

end SlopeBound
end Ricci5.Kummer.RealGeometry
