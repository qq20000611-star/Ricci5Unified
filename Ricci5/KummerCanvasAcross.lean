import Ricci5.KummerCanvasStep

/-! # Descent of the transverse metric and horizontal lift as germs in all variables -/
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
    {p q : Room} {x y : C2} {M N : Form Room} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}
variable [FlatShape] {A B : Site} {P Q : FiveManifold} {U F : Tensor}
    {i : ChartIndex} {S : ℝ}
open ProductAtlas.Site
variable (h : Collar.Fits S) (m : Good S A P) (n : Good S B P) (k : Mark.Band b)
include h m n k

theorem plates : Mount.Fits (plate S A.index) (plate S B.index) (A.change B) b
    (lateral (A.chart P)) := by
  have smooth := (charts m.1 n.1).smooth
  refine ⟨smooth,?_,?_⟩
  all_goals
    rw [BaseMetric.lateral_at]
    have a := ((A.source P).mp m.1).1
    have w := A.plane.map_source a
    let f := fun x : C2 => (A.plane.symm x,P.2)
    have d : Tendsto f (𝓝 (A.plane P.1)) (𝓝 P) := by
      have i := (A.plane.continuousAt_symm w).tendsto.prodMk_nhds
        (tendsto_const_nhds (x:=P.2))
      rw [A.plane.left_inv a] at i
      exact i
    filter_upwards [continuousAt_snd.eventually (d.eventually m.near),
      continuousAt_snd.eventually (d.eventually n.near),
      continuousAt_snd.eventually (A.plane.open_target.mem_nhds w),
      continuousAt_fst.eventually k.nearby] with q ma mb t v
    have r := BaseMetric.across h v ma mb
    have j := transverse ma.1 mb.1
    have y : A.plane (f q.2).1 = q.2 := A.plane.right_inv t
    rw [y] at r j
    simp only [j]
  · exact fun y z => (r.leaf y z).symm
  · exact fun w => (r.drift w).symm

end Ricci5.Canvas
