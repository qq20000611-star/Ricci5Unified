import Ricci5.KummerCanvasPosition
import Ricci5.KummerSliceHeatConvolve

/-! # Reading regular inputs and transporting local Hölder conditions from active charts -/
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

open SliceHeat
variable {f : Path}

theorem Valid.ready_here (v : Valid S T f U)
    (m : z.2 ∈ BaseMetric.domain S A) (e : z.1 ∈ Ico 0 T) :
    ∃ D, Ready D (plate S A.index) (current f z) (A.take U) z := by
  obtain ⟨D,k⟩ := v.ready z.1 e
  have a := k _ A m.2
  rw [A.chart.right_inv m.1,show (A.chart.symm z.2).2 = Circle.exp (height z.2) by
    rw [A.back]; rfl] at a
  exact ⟨D,a⟩

theorem forcing (h : Collar.Fits S) (k : Fraction α) (p : 0 ≤ T)
    (g : ∀ (A : Site) (z : Y), z.2 ∈ BaseMetric.domain S A → z ∈ slab T →
      ∀ c, Local T α (A.take F c) z) : Forcing T α F := by
  intro A z m u c
  exact single_local p (CapWrite.transfer (L:=single T p) (D:=fun _ => F) h k
    (fun B y b d j => uniform_single p (g B y b d j)) m u c)

omit [FlatShape] in
theorem smaller (d : r < T) (m : z ∈ slab r) : z.1 ∈ Ico 0 T := ⟨m.1,m.2.trans_lt d⟩

end Ricci5.Canvas
