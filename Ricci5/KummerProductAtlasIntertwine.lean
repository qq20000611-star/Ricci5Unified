import Ricci5.KummerProductAtlasMove

/-! # Commutation of chart changes with the linear action in matched frames -/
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

theorem at_target (g : G) (m : u ∈ a.chart.target) :
    turn g u ∈ (a.moved g).chart.target ∧
    (a.moved g).chart.symm (turn g u) = travel g (a.chart.symm u) := by
  obtain ⟨n,e⟩ := matched g (a.chart.map_target m)
  rw [a.chart.right_inv m] at e
  rw [←e]
  exact ⟨(a.moved g).chart.map_source n,(a.moved g).chart.left_inv n⟩

theorem equivariant (g : G) (m : p ∈ a.chart.source) (n : p ∈ b.chart.source) :
    ((a.moved g).jac (b.moved g) (travel g p)).comp (turn g).toContinuousLinearMap =
    (turn g).toContinuousLinearMap.comp (a.jac b p) := by
  have e : ((a.moved g).convert (b.moved g)) ∘ turn g =ᶠ[𝓝 (a.chart p)]
      (turn g) ∘ a.convert b := by
    have l := a.chart.map_source m
    filter_upwards [a.chart.open_target.mem_nhds l,(a.chart.continuousAt_symm l).eventually
      (b.chart.open_source.mem_nhds (show a.chart.symm (a.chart p) ∈ b.chart.source by
        rwa [a.chart.left_inv m]))] with v k j
    simp only [convert,Function.comp_apply,(at_target g k).2,(matched g j).2]
  have h := at_source (matched g m).1 (matched g n).1
  rw [(matched g m).2] at h
  have d := (h.differentiableAt (by simp)).hasFDerivAt.comp (a.chart p)
    (turn g).hasFDerivAt
  have j := (turn g).hasFDerivAt.comp (a.chart p)
    ((at_source m n).differentiableAt (by simp)).hasFDerivAt
  rw [jac,(matched g m).2]
  exact (d.congr_of_eventuallyEq e.symm).unique j

end Site

end Ricci5.ProductAtlas
