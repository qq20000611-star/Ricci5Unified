import Ricci5.KummerEndLocalView

/-! # Read the actual five-dimensional source in a polar chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.EndLocal

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude)
open Kummer.Residual
open ALE (Spin fromEuler)
open EguchiHanson EguchiHanson.AngularForms
open BoltFrame (material point)
variable [FlatShape] {v : Spin} {x y z : Space4} {a r t T S α : ℝ}

open Kummer.AxisHeat ProductAtlas Parametrix AtlasHeat
open HeatGauge (eu)
open CapRead (site record)
variable {b : Tip} {U F : Tensor} {c : Arc} {f : BaseMetric.Path}
  {s : Collar.Fits S} {u : Space Space4} {W : J → Field}

variable (h : Core S v x) (j : r ∈ c.map.target)
include h j

omit h j [FlatShape] in
theorem value_sub (a b : Fibre) (u w : E) :
    value (a-b) u w = value a u w - value b u w := by
  simp only [value_sum, Pi.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib]

theorem taken (s : Collar.Fits S) (m : t ∈ Icc 0 T)
    (e : Frozen.Strip.Evolves s T f F U) (b : Tip) :
    live ((site b false c).take F) (t,coords x r) =
      ProductAtlas.action (Frozen.model s (f t (Circle.exp r))) U (site b false c) T t (coords x r) := by
  let a := site b false c
  have l : coords x r ∈ a.chart.target := (domain h j s b).1
  have q := e a t (a.chart.symm (coords x r)) m (a.chart.map_target l)
  rw [a.chart.right_inv l] at q
  have l' : (a.chart.symm (coords x r)).2 = Circle.exp r := by
    rw [coords,show a = site b false c from rfl,CapRead.realPoint_eq]
    rfl
  rw [l'] at q
  exact q.symm

end Ricci5.EndLocal
