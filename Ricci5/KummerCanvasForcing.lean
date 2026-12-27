import Ricci5.KummerCanvasLocal
import Ricci5.KummerCanvasActive

/-! # Local regularity on all closed subintervals of the open terminal strip -/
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

variable {f : Path}
theorem Valid.forcing (v : Valid S T f U) (h : Collar.Fits S)
    (k : Fraction α) (p : 0 ≤ r) (d : r < T)
    (l : ∀ z ∈ slab r, Mild r α (current f) z)
    (q : RegularField r α U) : Forcing r α (supply h T f U) := by
  apply Canvas.forcing h k p
  intro A z m e c
  obtain ⟨D,a⟩ := v.ready_here m (smaller d e)
  refine (local_output k e (q A z m.1 e) (l z e) a c).congr ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuousAt_snd.eventually ((BaseMetric.domain_open S A).mem_nhds m))] with y i j
  exact (congrFun (v.live_at h j (smaller d i)) c).symm

end Ricci5.Canvas
