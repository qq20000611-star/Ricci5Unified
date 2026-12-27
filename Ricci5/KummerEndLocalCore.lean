import Ricci5.KummerEndLocalMap

/-! # Pullback of the unshifted frozen reference in the interior of a cap -/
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

def lifted (W : J → Field) (t : ℝ) := Relabel.read chartMap (ProductAtlas.field W t)

variable (k : Mark.Band v) (h : Core S v x) (j : r ∈ c.map.target)
include h j

theorem domain (s : Collar.Fits S) (b : Tip) :
    coords x r ∈ BaseMetric.domain S (site b false c) := by
  have l := CapRead.place b false (h.locality s) j
  exact ⟨l,(site b false c).chart.map_target l,mem_univ _⟩

include k

theorem frozen_base (s : Collar.Fits S) (b : Tip) (t : ℝ) :
    ProductAtlas.field ((site b false c).take (Frozen.model s v)) t (chartMap (r,x)) =
      BaseMetric.block (Mark.affine v (point false x)) := by
  have e : live ((site b false c).take (Frozen.model s v)) (t,coords x r) =
      BaseMetric.stack (Mark.affine v (point false x)) := by
    change Frozen.table s _ (v,coords x r) = _
    rw [Frozen.active s k (domain h j s b)]
    simp only [BaseMetric.localBase,BaseMetric.lateral,coords,flat.symm_apply_apply]
    exact congrArg BaseMetric.stack (h.metric s k)
  unfold ProductAtlas.field
  rw [show chartMap (r,x) = eu.symm (coords x r) from rfl,eu.apply_symm_apply,e]
  apply build_read
  intro i l
  rw [BaseMetric.block_eval,BaseMetric.block_eval,Mark.affine_symm,mul_comm]

theorem frozen_plot (s : Collar.Fits S) (b : Tip) (t : ℝ) :
    lifted ((site b false c).take (Frozen.model s v)) t (r,x) =
      Relabel.cylinder (Spatial.raw (magnitude v)) (r,x) := by
  apply ContinuousLinearMap.ext; intro y
  apply ContinuousLinearMap.ext; intro z
  change ProductAtlas.field _ _ _ (fderiv ℝ chartMap (r,x) y) (fderiv ℝ chartMap (r,x) z) =
    Kummer.Residual.block 1 (Spatial.raw (magnitude v) x) y z
  rw [frozen_base k h j,jac h.regular,jac h.regular,BaseMetric.block_eval,block_apply]
  simp only [show ∀ w, eu (BaseMetric.tangent w) = flat (w.2,w.1) from fun _ => rfl,
    BaseMetric.height,BaseMetric.lateral,flat.symm_apply_apply,affine k h.regular,one_mul]
  rfl

end Ricci5.EndLocal
