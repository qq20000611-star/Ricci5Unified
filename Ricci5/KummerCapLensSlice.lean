import Ricci5.KummerCapReadPull
import Ricci5.KummerReadingEquation

/-! # All fifteen components on the real lift of an affine chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable [FlatShape] {b : Tip} {d : Bool} {p q : C2} {U W : Tensor}
  {x : E} {z : Y} {a : Arc} {r s t T α : ℝ}

def point (b : Tip) (d : Bool) (x : E) := realPoint b d (lateral x) (height x)

def slice (b : Tip) (d : Bool) (U : Tensor) (j : J) (z : Y) : ℝ :=
  let P := point b d z.2
  (site b d (arc_at (height z.2)).choose).pick P (U (z.1,P)) j

theorem flat_jac {P : FiveManifold} {a' : Arc}
    (m : P ∈ (site b d a).chart.source) (n : P ∈ (site b d a').chart.source) :
    (site b d a).jac (site b d a') P = ContinuousLinearMap.id ℝ E := by
  have t := (((site b d a).source _).mp m).1
  have v := (((site b d a').source _).mp n).1
  have g := (site b d a).plane.map_source t
  have e : (site b d a).plane.symm ((site b d a).plane P.1) ∈
      (site b d a').plane.source := by rwa [(site b d a).plane.left_inv t]
  have k : (site b d a).change (site b d a') =ᶠ[𝓝 ((site b d a).plane P.1)] capChange d d :=
    (@cap_chart_formula _ b b d d (CapRead.nonempty b d) (CapRead.nonempty b d) _ g e).2.2
  have f : capChange d d = id := by funext y; simp [capChange]
  apply ContinuousLinearMap.ext
  intro w
  rw [BaseMetric.split_jac m n,k.fderiv_eq,f,fderiv_id]
  exact BaseMetric.split w

theorem agree (m : lateral x ∈ affineDomain) (h : height x ∈ a.map.target)
    (U : Tensor) (t : ℝ) :
    live (slice b d U) (t,x) = live ((site b d a).take U) (t,x) := by
  let P := point b d x
  let A := site b d a
  have u := entry b d m (arc_at (height x)).choose_spec
  have v := entry b d m h
  have e := Site.pick_convert u v (A.pick P (U (t,P)))
  rw [flat_jac u v,assign_id,show ((site b d a).pick (realPoint b d (lateral x) (height x))).symm
    (A.pick P (U (t,P))) = U (t,P) from (A.pick P).symm_apply_apply _] at e
  have y : A.chart.symm x = P := by
    simpa only [BaseMetric.split,A,P,point] using CapRead.realPoint_eq b d a (lateral x) (height x)
  funext j
  change _ = A.pick (A.chart.symm x) (U (t,A.chart.symm x)) j
  rw [y]
  exact congrFun e j

end Ricci5.CapLens
