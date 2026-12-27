import Ricci5.KummerNonlinearSolution

/-! # Identification of the frozen two-jet in the period-adapted frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.MatchFlow

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

def frozen (A : Site) (b : Spin) := A.take (Frozen.model fits b)

theorem value (m : z.2 ∈ BaseMetric.domain patch A) (l : Mark.Band b) :
    sectionAt (frozen A b) z.1 (height z.2) =ᶠ[𝓝 ((0,lateral z.2) : Room)]
      (plate patch A.index).ambient (b,0,0,0) := by
  have h := (Canvas.point_smooth (height z.2)).continuous.continuousAt
    (x:=(0,lateral z.2))
  have k := h.eventually ((BaseMetric.domain_open patch A).eventually_mem
    (by rw [Canvas.point_center]; exact m))
  filter_upwards [k] with q n
  change decode (Frozen.table fits A (b,point (height z.2) q)) = _
  rw [Frozen.active fits l n]
  change decode (BaseMetric.stack (Collar.vertical patch b A.index
      (lateral (point (height z.2) q)))) = _
  rw [Canvas.stack]
  have e : lateral (point (height z.2) q) = q.2 := by
    rw [Canvas.point_apply,lateral,flat.symm_apply_apply]
  rw [e,Sheet.ambient,Pencil.along]
  simp [Stroke.curve,Stroke.value,Stroke.slope,Stroke.bend]

theorem fixed (m : z.2 ∈ BaseMetric.domain patch A) (l : Mark.Band u.value) :
    sample (frozen A u.value) z = (plate patch A.index).lock u (lateral z.2) := by
  have e := value m l
  exact Prod.ext e.eq_of_nhds (Prod.ext e.fderiv_eq e.fderiv.fderiv_eq)

end Ricci5.MatchFlow
