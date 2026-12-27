import Ricci5.KummerEndLocalLaplacian

/-! # Exact frozen Laplacian of the actual five-dimensional solution -/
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

variable (p : CapRead.Regular T S α f U) (m : t ∈ Icc 0 T)
include p m

open Spatial (standard raw raiseRaw)
variable {I : Type} [Fintype I] (ξ : Kummer.Residual.Frame Space4 I)

def sourceSite (b : Tip) (c : Arc) (U : Tensor) := (site b false c).take U
def localLap (s : Collar.Fits S) (v : Spin) (b : Tip) (c : Arc) (U : Tensor) (t : ℝ)
    (x : Space4) (r : ℝ) :=
  let A := sourceSite b c (Frozen.model s v)
  let Z := (t,coords x r)
  diffused (layer A Z) (raise A Z) (layer (sourceSite b c U) Z)

theorem lap (s : Collar.Fits S) (k : Mark.Band v) (b : Tip) (y z : Space4) :
    value (localLap s v b c U t x r) (vector x y) (vector x z) =
      Spatial.form ((record f T S U b).second (t,r) x) y z +
      Spatial.form (CapTest.linear ξ (magnitude v) (TestZone.restrict S b U t r) x) y z := by
  have a := (Frozen.admissible s k p.fraction p.pos).point
    (site b false c) (t,coords x r) (domain h j s b).1 m
  have n : ContDiffAt ℝ 2 (raw (magnitude v)) x :=
    (Spatial.smooth_raw k.pos).contDiffAt.of_le (by simp)
  have q : (spatial (Relabel.cylinder (raw (magnitude v))) (r,x)).Metric
      (sharpBlock 1 (raiseRaw (magnitude v) x)) := by
    rw [Relabel.cylindrical _ n]
    exact Jet.Metric.product 1 (Spatial.regular_raw k.pos h.regular).metric one_pos
  let A := (site b false c).take (Frozen.model s v)
  let B := (site b false c).take U
  let Z : Y := (t,coords x r)
  have e := Relabel.natural (x:=(r,x)) (φ:=chartMap)
    (f:=ProductAtlas.field A t) (u:=ProductAtlas.field B t)
    (t:=Relabel.cylinder (raw (magnitude v))) (b:=raise A Z)
    (d:=sharpBlock 1 (raiseRaw (magnitude v) x)) split ξ.axial (standard 5)
    (smooth h.regular r) (inj k h.regular r) (field_here a.1) (field_here (smooth_here h j p m b))
    (metric_eq h j s k b t) (Relabel.cylinder_smooth r n) (layer_metric (U:=A) (z:=Z) a.1 a.2.1) q (up y) (up z)
  rw [vert h.regular,vert h.regular] at e
  rw [← product_lap h j p m ξ k b y z]
  have l := value_lap (g:=layer A Z) (b:=raise A Z) (l:=layer B Z)
    (layer_sym (smooth_here h j p m b)) (vector x y) (vector x z)
  exact l.trans e.symm

end Ricci5.EndLocal
