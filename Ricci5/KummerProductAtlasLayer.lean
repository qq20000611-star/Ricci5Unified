import Ricci5.KummerProductAtlasSlice
import Ricci5.KummerProductAtlasBasis

/-! # The full spatial two-jet recovered from scalar spatial derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

open AtlasHeat Parametrix
variable {g l : Jet Space5} {b : Sharp Space5} {x y : Space5}
  {U W : J → Field} {T α t : ℝ} {z : Y} {i j k : Ix} {c d : J}

def first (U : J → Field) (j : Ix) : J → Field := fun c => ds j (U c)

theorem field_dd (s : ∀ c, ContDiffAt ℝ 2 (slice (U c) t) (eu x)) (i j : Ix) :
    fderiv ℝ (fderiv ℝ (field U t)) x (unit i) (unit j) =
      build (fun c => ds i (ds j (U c)) (t,eu x)) := by
  have r (c : J) : ContDiffAt ℝ 1 (slice (first U j c) t) (eu x) :=
    ((s c).fderiv_right (m:=1) le_rfl).clm_apply contDiffAt_const
  refine Eq.trans ?_ (field_d r i)
  have h : (fun p => fderiv ℝ (field U t) p (unit j)) =ᶠ[𝓝 x] field (first U j) t := by
    have m : ∀ᶠ y in 𝓝 (eu x), ∀ c, ContDiffAt ℝ 2 (slice (U c) t) y :=
      eventually_all.mpr fun c => (s c).eventually (by norm_num)
    filter_upwards [eu.continuousAt.eventually m] with p hp
    exact field_d (fun c => (hp c).of_le (by norm_num)) j
  have d := ((field_smooth s).fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero
  have a := evald (Kummer.Residual.line d (unit i)) (unit j)
  have e : Tendsto (ray x (unit i)) (𝓝 0) (𝓝 x) := by
    simpa using (ray_diff x (unit i)).continuousAt.tendsto
  exact (a.congr_of_eventuallyEq (h.comp_tendsto e).symm).unique
    (Kummer.Residual.line ((field_smooth r).differentiableAt one_ne_zero) _)

theorem layer_low (s : ∀ c, Smooth T (U c) z) :
    low (layer U z) = lower (live U z) (fun i c => ds i (U c) z) := by
  obtain ⟨t,y⟩ := z
  obtain ⟨x,rfl⟩ := eu.surjective y
  simp only [layer,eu.symm_apply_apply]
  exact lower_rep rfl (fun i => field_d (fun c => (s c).space.of_le (by norm_num)) i)

theorem layer_dd (s : ∀ c, Smooth T (U c) z) (i j : Ix) :
    (layer U z).dd (unit i) (unit j) = build (fun c => ds i (ds j (U c)) z) := by
  obtain ⟨t,y⟩ := z
  obtain ⟨x,rfl⟩ := eu.surjective y
  simp only [layer,eu.symm_apply_apply]
  exact field_dd (fun c => (s c).space) i j

end Ricci5.ProductAtlas
