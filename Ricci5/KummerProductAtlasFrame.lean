import Ricci5.KummerProductAtlasPick
import Ricci5.KummerProductAtlasFamily
import Ricci5.KummerAtlasHeatParabolic

/-! # Smooth coordinate matrices for the global tensor frames -/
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

open AtlasHeat Parametrix

def frame (a : Site) (Q : Coeff J) : Frame FiveManifold J := ⟨a.chart,a.pick,Q⟩

theorem rotate (m : u ∈ a.chart.target) (n : a.chart.symm u ∈ b.chart.source)
    (Q P : Coeff J) (h : Fibre) :
    (a.frame Q).rotate (b.frame P) u h = assign (fderiv ℝ (a.convert b) u) h := by
  simpa only [jac,a.chart.right_inv m] using! pick_convert (a.chart.map_target m) n h

theorem smooth_matrix (m : u ∈ a.chart.target) (n : a.chart.symm u ∈ b.chart.source)
    (Q P : Coeff J) (c d : J) :
    ContDiffAt ℝ ∞ ((a.frame Q).matrix (b.frame P) c d) u := by
  let _ : DecidableEq J := Classical.typeDecidableEq J
  refine (assign_smooth ((smooth m n).fderiv_right (by simp))
    (contDiffAt_const (c := Pi.single d (1:ℝ))) c).congr_of_eventuallyEq ?_
  filter_upwards [a.chart.open_target.mem_nhds m,(a.chart.continuousAt_symm m).eventually
    (b.chart.open_source.mem_nhds n)] with v e f
  exact congrFun (rotate e f Q P (Pi.single d (1:ℝ))) c

end Site

end Ricci5.ProductAtlas
