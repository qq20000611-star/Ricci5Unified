import Ricci5.KummerCanvasImport
import Ricci5.KummerCanvasPosition
import Ricci5.KummerPencilPoint

/-! # Local Hölder continuity of the nonlinear output -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Canvas

set_option synthInstance.maxSize 6000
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

abbrev Arguments := Sheet.Point C2
def data (f : Path) (V : J → Field) (z : Y) : Arguments :=
  ((current f z,lateral z.2),sample V z)

def evaluate (H : Sheet C2) (p : Arguments) : Fibre := storeForm (H.point frame p)

theorem realize (H : Sheet C2) (f : Path) (V : J → Field) (z : Y) :
    evaluate H (data f V z) = output H (current f z) V z := rfl

theorem smooth_eval {p : Arguments} (k : H.Sound p.1.1.value p.1.2)
    (m : Positive (H.back p.1.1 p.1.2 + p.2).val) : ContDiffAt ℝ 1 (evaluate H) p := by
  have h := Sheet.smooth_point (H:=H) frame (p:=p) k m
  exact storeForm.contDiff.contDiffAt.comp p (f:=H.point frame) (h.of_le (by simp))

variable {f : Path}
theorem mild_data (k : Fraction α) (m : z ∈ slab T) (d : ∀ c, Second T α (V c) z)
    (h : Mild T α (current f) z) : Mild T α (data f V) z :=
  (h.prod (mild_lateral k z T)).prod (mild_sample k m d)

theorem local_output (k : Fraction α) (m : z ∈ slab T) (d : ∀ c, Second T α (V c) z)
    (h : Mild T α (current f) z) (l : Ready s H (current f z) V z) (j : J) :
    Local T α (fun y => output H (current f y) V y j) z := by
  have g := smooth_eval (H:=H) (p:=data f V z) l.sound l.pos
  have a := (mild_data k m d h).comp g
  exact (a.comp (contDiffAt_apply ℝ ℝ j _)).scalar

end Ricci5.Canvas
