import Ricci5.KummerEndLocalView

/-! # Classical regularity in the full polar product chart -/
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

omit h j p m [FlatShape] in
theorem field_here {W : J → Field} (w : ∀ l, Smooth T (W l) (t,coords x r)) :
    ContDiffAt ℝ 2 (ProductAtlas.field W t) (chartMap (r,x)) := by
  apply ProductAtlas.field_smooth
  rw [chartMap,eu.apply_symm_apply]
  exact fun l => (w l).space

theorem smooth_here (b : Tip) :
    ∀ l, Smooth T ((site b false c).take U l) (t,coords x r) :=
  fun l => (p.strong _ _ (domain h j p.fit b).1 m l).smooth.self_of_nhdsWithin m

theorem regular (b : Tip) :
    ContDiffAt ℝ 2 (lifted ((site b false c).take U) t) (r,x) :=
  Relabel.read_smooth (smooth h.regular r) (field_here (smooth_here h j p m b))

theorem leaf (b : Tip) :
    (spatial (lifted ((site b false c).take U) t) (r,x)).leaf =
      spatial (Spatial.form ∘ TestZone.restrict S b U t r) x := by
  apply Relabel.leaf (regular h j p m b) ((p.deck m b r).2 x h.regular).diff
  exact h.near.mono fun _ l => block_eq l j p.fit b U t

end Ricci5.EndLocal
