import Ricci5.KummerEndLocalRegular

/-! # The two axial derivatives appearing in the compact moment equation -/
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

theorem second (b : Tip) (y z : Space4) :
    (spatial (lifted ((site b false c).take U) t) (r,x)).dd axis axis (up y) (up z) =
      Spatial.form ((record f T S U b).second (t,r) x) y z := by
  let H := CapRead.field S b U
  let L := CapRead.slope H
  let P := point false x
  let i := fderiv ℝ (point false) x y
  let l := fderiv ℝ (point false) x z
  have e := CapRead.model p.fit T b U
  have a (w : ℝ) : HasDerivAt (fun s => H t s false P i l) (L t w false P i l) w :=
    evald (evald (e.derivative p.initial.1 m w false P) i) l
  have d := evald (evald ((e.slope_model p.initial.1).derivative p.second m r false P) i) l
  change _ = Spatial.form (material (CapRead.slope L t r) x) y z
  rw [BoltFrame.material_at]
  refine Relabel.second_axis (regular h j p m b) ?_ a d
  filter_upwards [c.map.open_target.eventually_mem j] with s n
  rw [← block_eq h n p.fit,TestZone.restrict,BoltFrame.material_at]

end Ricci5.EndLocal
