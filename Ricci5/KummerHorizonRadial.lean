import Ricci5.KummerOutsideEverywhere
import Ricci5.KummerMarkDefect
import Ricci5.KummerPanelLimitLaw

/-! # A four-parameter radial profile of the true metric beyond the twisting annulus -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Horizon

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open ProductAtlas BaseMetric Mark Collar
open AtlasHeat Parametrix
variable [FlatShape] {x y : E} {t r a b S T α : ℝ} {q w : C2} {v u : Spin} {j : J} {z : Y}

def face (v : Spin) := (magnitude v)⁻¹ • v
def cost (v : Spin) (r : ℝ) := magnitude v ^ 2 / r^4

omit [FlatShape] in
theorem face_lift (h : Band v) : lift (face v) = lift v :=
  lift_scale _ (inv_pos.mpr h.pos)

theorem diag (h : Band v) (k : 0 < r) (m : 128 * scale v < flatNorm (r • q))
    (S : ℝ) (w : C2) :
    metric S v (r • q) w w = flatNorm w + cost v r *
      (Radial.cutoff (r^2/S * flatNorm q) * metricTail (face v) (cost v r) q w) := by
  have d : 2*magnitude (guide v) < flatNorm (r • q) := by rw [guide_area h]; linarith
  have p : 0 < flatNorm q := by
    rw [Annular.flatNorm_scale] at d
    exact pos_of_mul_pos_right ((mul_pos (by norm_num : (0:ℝ)<2) (guide_band h).pos).trans d)
      (sq_nonneg _)
  have i : leaf v (guide v) (r • q) w w - flatNorm w =
      cost v r * metricTail (face v) (cost v r) q w := by
    have e := ((guide_band h).outer d).2
    rw [leaf_diag,e.eq_of_nhds,e.fderiv_eq,ContinuousLinearMap.fderiv,guide_lift h,map_smul,
      metricTail,face_lift h,←isometry h.star_unit w]
    exact ALE.metric_scale k (by rwa [isometry h.star_unit]) _ _
  have f : fraction S (r • q) = Radial.cutoff (r^2/S * flatNorm q) := by
    rw [fraction,Annular.flatNorm_scale,div_mul_eq_mul_div]
  simp only [metric,add_apply,smul_apply,smul_eq_mul,euclid_diag,f,sub_eq_iff_eq_add.mp i]
  ring

end Ricci5.Horizon
