import Ricci5.KummerEndLocalCore

/-! # Identifying the physical vertical block and its chartwise time derivative -/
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

theorem read_here (s : Collar.Fits S) (b : Tip) (U : Tensor) (t : ℝ) (y z : Space4) :
    Spatial.form (TestZone.restrict S b U t r x) y z =
      value (live ((site b false c).take U) (t,coords x r)) (vector x y) (vector x z) := by
  rw [TestZone.restrict,BoltFrame.material_at,CapRead.at_site (h.locality s) j,
    CapRead.full s (by rw [radius h.regular]; exact h.small.le),one_smul]
  rfl

theorem block_eq (s : Collar.Fits S) (b : Tip) (U : Tensor) (t : ℝ) (y z : Space4) :
    Spatial.form (TestZone.restrict S b U t r x) y z =
      lifted ((site b false c).take U) t (r,x) (up y) (up z) := by
  rw [read_here h j s]
  change _ = ProductAtlas.field _ _ _ (fderiv ℝ chartMap _ (up y)) (fderiv ℝ chartMap _ (up z))
  rw [vert h.regular,vert h.regular,ProductAtlas.field,chartMap,eu.apply_symm_apply]
  rfl

theorem time_eq (p : CapRead.Regular T S α f U) (m : t ∈ Icc 0 T) (b : Tip) (y z : Space4) :
    Spatial.form ((record f T S U b).time (t,r) x) y z =
      value (timeRate T ((site b false c).take U) (t,coords x r)) (vector x y) (vector x z) := by
  have l := (CapRead.model p.fit T b U).temporal_model p.time p.pos
  change Spatial.form (material (CapRead.dtField T (CapRead.field S b U) t r) x) y z = _
  rw [BoltFrame.material_at,l.chart t m c r j _ _ (h.locality p.fit),
    CapRead.full p.fit (by rw [radius h.regular]; exact h.small.le),one_smul]
  rfl

theorem metric_eq (s : Collar.Fits S) (k : Mark.Band v) (b : Tip) (t : ℝ) :
    Relabel.cylinder (Spatial.raw (magnitude v)) =ᶠ[𝓝 (r,x)]
      lifted ((site b false c).take (Frozen.model s v)) t := by
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually (c.map.open_target.eventually_mem j),
    continuous_snd.continuousAt.tendsto.eventually h.near] with w l n
  exact (frozen_plot k n l s b t).symm

end Ricci5.EndLocal
