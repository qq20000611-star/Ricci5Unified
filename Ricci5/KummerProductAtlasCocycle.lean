import Ricci5.KummerProductAtlasChange
import Ricci5.KummerProductAtlasPull

/-! # Derivative cocycle on triple overlaps -/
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

def jac (a b : Site) (p : FiveManifold) := fderiv ℝ (a.convert b) (a.chart p)

theorem jac_self (m : p ∈ a.chart.source) :
    a.jac a p = ContinuousLinearMap.id ℝ E := by
  have h : a.convert a =ᶠ[𝓝 (a.chart p)] id :=
    Filter.Eventually.mono (a.chart.open_target.mem_nhds (a.chart.map_source m)) fun _ k => a.chart.right_inv k
  exact h.fderiv_eq.trans (fderiv_id)

theorem jac_comp {c : Site} (m : p ∈ a.chart.source) (n : p ∈ b.chart.source)
    (k : p ∈ c.chart.source) : a.jac c p = (b.jac c p).comp (a.jac b p) := by
  have e : a.convert b (a.chart p) = b.chart p := congrArg _ (a.chart.left_inv m)
  have h : a.convert c =ᶠ[𝓝 (a.chart p)] b.convert c ∘ a.convert b := by
    filter_upwards [(a.chart.continuousAt_symm (a.chart.map_source m)).eventually (b.chart.open_source.mem_nhds
      (show a.chart.symm (a.chart p) ∈ b.chart.source by rwa [a.chart.left_inv m]))]
      with x hx
    exact (congrArg c.chart (b.chart.left_inv hx)).symm
  unfold jac
  rw [h.fderiv_eq,fderiv_comp _ (by rw [e]; exact (at_source n k).differentiableAt (by simp))
    ((at_source m n).differentiableAt (by simp)),e]

end Site

end Ricci5.ProductAtlas
