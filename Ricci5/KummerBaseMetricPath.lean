import Ricci5.KummerBaseMetricGlobal

/-! # An axial period produces a global time-dependent background -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BaseMetric

open ProductAtlas Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open Kummer.Residual (Form Space)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
variable {M : Mark.Tensor} {v w : Spin} {x y : E} 
  {S T α t : ℝ} {z : Y}

variable [FlatShape] {p q : FiveManifold} {a b : Site}

open Collar (Fits)
open ProductAtlas.Site

abbrev Path := ℝ → Circle → Spin
def period (f : Path) (z : Y) := f z.1 (Circle.exp (height z.2))
def reference (s : Fits S) (f : Path) : Tensor :=
  fun p => frozen s (f p.1 p.2.2) p.2

def domain (S : ℝ) (a : Site) : Set E :=
  {x | x ∈ a.chart.target ∧ Good S a (a.chart.symm x)}

theorem domain_open (S : ℝ) (a : Site) : IsOpen (domain S a) :=
  isOpen_iff_mem_nhds.mpr fun _ h =>
    inter_mem (a.chart.open_target.mem_nhds h.1)
      ((a.chart.continuousAt_symm h.1) ((Good.openSet S a).mem_nhds h.2))

theorem domain_mem (m : Good S a p) : a.chart p ∈ domain S a :=
  ⟨a.chart.map_source m.1,by rw [a.chart.left_inv m.1]; exact m⟩

theorem read_reference (s : Fits S) {f : Path} (h : Mark.Band (period f z))
    (m : z.2 ∈ domain S a) :
    live (a.take (reference s f)) z = localBase S (period f z) a (lateral z.2) := by
  have e : (a.chart.symm z.2).2 = Circle.exp (height z.2) := by rw [a.back]; rfl
  have n : a.plane (a.chart.symm z.2).1 = lateral z.2 := by
    rw [←lateral_at a (a.chart.symm z.2),a.chart.right_inv m.1]
  change a.pick _ (frozen s (f z.1 (a.chart.symm z.2).2) _) = _
  rw [e]
  exact (read_frozen s h m.2).trans (congrArg _ n)

end Ricci5.BaseMetric
