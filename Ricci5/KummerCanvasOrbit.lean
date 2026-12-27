import Ricci5.KummerCanvasReflection

/-! # Equivariance of the nonlinear global tensor at each time -/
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

theorem orbit (h : Collar.Fits S) (k : Mark.Band u.value)
    (m : admissibleAt S T u U t P) (g : G)
    (n : admissibleAt S T w U t (travel g P)) (l : u = Mount.turn (parity g) w)
    (e : Symmetric U) :
    ProductAtlas.response g P (Site.base P) (assemble h w U t (travel g P)) = assemble h u U t P := by
  subst u
  obtain ⟨A,r⟩ := BaseMetric.exists_good h P
  have y := Site.matched g r.1
  have a := act_transport U g (A.chart.map_source r.1)
  rw [e g] at a
  have c := n _ (r.travel g)
  rw [y.2,shift] at c
  have q := (mirror_bridge g (A.chart P)).output_eq a
    (identity (plate S A.index) w.value _) (m _ r) c
  apply (A.pick P).injective
  have j := act_at g r.1 (fun _ => assemble h w U t (travel g P)) t
  change A.pick P (ProductAtlas.response g P (Site.base P) (assemble h w U t (travel g P))) =
    sign g ((A.moved g).pick (travel g P) (assemble h w U t (travel g P))) at j
  rw [j,compute h k r m,compute h (show Mark.Band w.value from k) (r.travel g) n]
  unfold views
  rw [shift,y.2]
  exact q.symm

end Ricci5.Canvas
