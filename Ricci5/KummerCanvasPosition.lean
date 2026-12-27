import Ricci5.KummerCanvasSupply
import Ricci5.KummerCapWriteCoefficient

/-! # Spacetime regularity of the lateral coordinate and the lift of a period field -/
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

variable {f : Path}

theorem lateral_smooth : ContDiff ℝ ∞ lateral := by unfold lateral; fun_prop

theorem mild_lateral (k : Fraction α) (z : Y) (T : ℝ) :
    Mild T α (fun y => lateral y.2) z :=
  (CapWrite.mild_lateral k z T).comp (f:=lateral)
    ((lateral_smooth.of_le (by simp)).contDiffAt)

theorem input_smooth {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {U : E' → Stroke} {L : E' → C2} {d : E'}
    (h : H.Regular (U d).value (L d)) (m : ContDiffAt ℝ ∞ U d)
    (n : ContDiffAt ℝ ∞ L d) :
    ContDiffAt ℝ ∞ (fun p => H.input (U p) (L p)) d :=
  Sheet.Moving.input_smooth (K:=fun _ => H) (U:=U) (P:=L) (h.moving d) m n

end Ricci5.Canvas
