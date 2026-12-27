import Ricci5.KummerProductAtlasFrame
import Ricci5.KummerProductAtlasNatural

/-! # Invertible linear part of each product coordinate change -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer
open scoped Manifold
variable {x y : Circle} {t z w : ℝ}

open Kummer.AxisHeat
variable [FlatShape]

namespace Site
variable {a b : Site} {p q : FiveManifold} {u v : E}

def arrow (m : p ∈ a.chart.source) (n : p ∈ b.chart.source) : E ≃L[ℝ] E where
  toFun := a.jac b p
  invFun := b.jac a p
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := DFunLike.congr_fun
    ((jac_comp m n m).symm.trans (jac_self m)) x
  right_inv x := DFunLike.congr_fun
    ((jac_comp n m n).symm.trans (jac_self n)) x
  continuous_toFun := (a.jac b p).continuous
  continuous_invFun := (b.jac a p).continuous

def step (m : p ∈ a.chart.source) (n : p ∈ b.chart.source) : Transition (a.chart p) :=
  ⟨a.convert b,(at_source m n).of_le (by norm_num),arrow m n,rfl⟩

theorem step_map (m : p ∈ a.chart.source) (n : p ∈ b.chart.source) (t : ℝ) :
    (step m n).map t = (t,b.chart p) :=
  Prod.ext rfl (congrArg b.chart (a.chart.left_inv m))

open AtlasHeat Parametrix
def take (a : Site) (U : Section FiveManifold J) (c : J) (z : Y) :=
  a.pick (a.chart.symm z.2) (U (z.1,a.chart.symm z.2)) c

theorem take_at (U : Section FiveManifold J) (m : p ∈ a.chart.source) (t : ℝ) :
    live (a.take U) (t,a.chart p) = a.pick p (U (t,p)) := by
  funext c
  simp only [live,take,a.chart.left_inv m]

theorem transports (m : p ∈ a.chart.source) (n : p ∈ b.chart.source)
    (U : Section FiveManifold J) : (step m n).Transports (a.take U) (b.take U) := by
  have d := a.chart.map_source m
  filter_upwards [a.chart.open_target.mem_nhds d,(a.chart.continuousAt_symm d).eventually
    (b.chart.open_source.mem_nhds (show a.chart.symm (a.chart p) ∈ b.chart.source by
      rwa [a.chart.left_inv m]))] with v h k t
  change _ = assign (fderiv ℝ (a.convert b) v) (live _ (t,b.chart (a.chart.symm v)))
  have j : a.jac b (a.chart.symm v) = fderiv ℝ (a.convert b) v := by
    rw [jac,a.chart.right_inv h]
  rw [take_at U k,←j,←pick_convert (a.chart.map_target h) k,LinearEquiv.symm_apply_apply]
  rfl

end Site

end Ricci5.ProductAtlas
