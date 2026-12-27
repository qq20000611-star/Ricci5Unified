import Ricci5.KummerCanvasPlate
import Ricci5.KummerCanvasBridge

/-! # Factoring inter-chart changes over the axial covering circle -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Canvas

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

variable {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}
variable [FlatShape] {A B : Site} {P Q : FiveManifold} {U F : Tensor}
    {i k : ChartIndex} {S : ℝ}

open ProductAtlas.Site
variable (m : P ∈ A.chart.source) (n : P ∈ B.chart.source)
include m n

theorem charts : Bridge (step m n) 1 (A.change B) := by
  have h : A.chart.symm (A.chart P) ∈ B.chart.source := by rwa [A.chart.left_inv m]
  obtain ⟨d,g⟩ := factored (A.chart.map_source m) h
  refine ⟨by norm_num,overlap (A.chart.map_source m) h,?_⟩
  have l : height (A.convert B (A.chart P)) = height (A.chart P)+d*(2*Real.pi) := by
    rw [g.eq_of_nhds,height,flat.symm_apply_apply]
    rfl
  filter_upwards [(near (A.chart P)).eventually g] with p hp
  change A.convert B _ = point (height (A.convert B (A.chart P))) _
  rw [hp,l]
  simp only [point_apply,flat.symm_apply_apply,Mount.map,one_mul,add_assoc]

theorem step_at : (step m n).φ (A.chart P) = B.chart P :=
  congrArg B.chart (A.chart.left_inv m)

theorem horizontal :
    ContDiffAt ℂ ⊤ (A.change B) (A.plane P.1) := by
  apply atlas_change_analytic A.member B.member
  · exact A.plane.map_source ((A.source P).mp m).1
  rw [A.plane.left_inv ((A.source P).mp m).1]
  exact ((B.source P).mp n).1

theorem transverse : fderiv ℝ (A.change B) (A.plane P.1) =
    (fderiv ℂ (A.change B) (A.plane P.1)).restrictScalars ℝ :=
  (((horizontal m n).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv

end Ricci5.Canvas
