import Ricci5.KummerCanvasAcross
import Ricci5.KummerCanvasOutput

/-! # The global frozen-subtracted tensor and its computation in any active chart -/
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

def views (S : ℝ) (u : Stroke) (U : Tensor) (t : ℝ) (P : FiveManifold) (A : Site) :=
  output (plate S A.index) u (A.take U) (t,A.chart P)

def admissibleAt (S T : ℝ) (u : Stroke) (U : Tensor) (t : ℝ) (P : FiveManifold) :=
  ∀ A : Site, Good S A P → Ready T (plate S A.index) u (A.take U) (t,A.chart P)

def assemble (h : Collar.Fits S) (u : Stroke) (U : Tensor) (t : ℝ) (P : FiveManifold) : Fibre :=
  let A := (BaseMetric.exists_good h P).choose
  (A.pick P).symm (views S u U t P A)

variable (h : Collar.Fits S) (k : Mark.Band u.value) (m : Good S A P)
    (g : admissibleAt S T u U t P)
include h k m g

theorem compare (n : Good S B P) : views S u U t P A =
    ProductAtlas.assign (A.jac B P) (views S u U t P B) := by
  have d := g A m
  rw [←Mount.turn_one u] at d
  have e := g B n
  rw [←step_at m.1 n.1] at e
  have r := (charts m.1 n.1).output_eq (transports m.1 n.1 U) (plates h m n k) d e
  rw [Mount.turn_one,step_at] at r
  exact r

theorem compute : A.pick P (assemble h u U t P) = views S u U t P A := by
  let B := (BaseMetric.exists_good h P).choose
  have n : Good S B P := (BaseMetric.exists_good h P).choose_spec
  change A.pick P ((B.pick P).symm (views S u U t P B)) = _
  rw [pick_convert m.1 n.1]
  exact (compare h k m g n).symm

end Ricci5.Canvas
