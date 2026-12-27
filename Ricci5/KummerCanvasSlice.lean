import Ricci5.KummerCanvasCenter

/-! # Atlas slices read at a moving centre and transport of their two-jets -/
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

def sectionAt (V : J → Field) (t o : ℝ) (p : Room) := decode (live V (t,point o p))

def sample (V : J → Field) (z : Y) : Jet Room :=
  spatial (sectionAt V z.1 (height z.2)) (0,lateral z.2)

theorem sample_val (V : J → Field) (z : Y) :
    (sample V z).val = decode (live V z) := by
  change decode (live V (z.1,point (height z.2) (0,lateral z.2))) = _
  rw [point_center]

theorem realized (a : E) : tangent (recenter (height a) (0,lateral a)) = eu.symm a := by
  apply eu.injective
  rw [eu.apply_symm_apply]
  exact point_center a

theorem section_eq (V : J → Field) (t o : ℝ) :
    sectionAt V t o = fun p => Relabel.field tangent (field V t) (recenter o p) := rfl

variable (k : ∀ c, Smooth T (V c) z)
include k

theorem original : ContDiffAt ℝ 2 (field V z.1)
    (tangent (recenter (height z.2) (0,lateral z.2))) := by
  apply field_smooth
  rw [realized,eu.apply_symm_apply]
  exact fun c => (k c).space

theorem regular :
    ContDiffAt ℝ 2 (sectionAt V z.1 (height z.2)) (0,lateral z.2) := by
  rw [section_eq]
  exact (Relabel.smooth (original k)).comp _ (f:=recenter (height z.2))
    (by unfold recenter; fun_prop)

theorem carries : Relabel.Carries tangent (layer V z) (sample V z) := by
  unfold sample
  rw [section_eq,offset_spatial (Relabel.smooth (original k))]
  have h := Relabel.carries (original k)
  rw [realized] at h
  exact h

theorem sym : (sample V z).Sym := Relabel.symmetry (carries k) (layer_sym k)

end Ricci5.Canvas
