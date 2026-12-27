import Ricci5.KummerFrozenJet

/-! # The frozen operator has the physical principal symbol and controlled lower-order coefficients -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Frozen

open Kummer Kummer.AxisHeat Kummer.Residual
open ProductAtlas AtlasHeat Parametrix
open HeatGauge (eu)
open ALE (Spin)
open Collar (Fits)
open BaseMetric (period reference lateral height)
variable [FlatShape] {T S α t : ℝ} {v : Spin} {x : E} {u : Space5} {z : Y}
  {a b : Site} {U W F : Tensor} {f : BaseMetric.Path}

def geometry (s : Fits S) (f : BaseMetric.Path) (a : Site) : Geometry :=
  fun z => layer (a.take (model s (period f z))) z
def dual (s : Fits S) (f : BaseMetric.Path) (a : Site) : Raises :=
  fun z => raise (a.take (model s (period f z))) z
def op (s : Fits S) (f : BaseMetric.Path) (a : Site) :=
  coefficients (geometry s f a) (dual s f a)

theorem dual_eq (s : Fits S) (f : BaseMetric.Path) (a : Site) :
    dual s f a = raise (a.take (reference s f)) := by
  funext y
  have e : (a.chart.symm y.2).2 = Circle.exp (height y.2) := by rw [a.back]; rfl
  have l : live (a.take (model s (period f y))) y = live (a.take (reference s f)) y := by
    change a.pick _ (BaseMetric.frozen s _ _) = a.pick _ (BaseMetric.frozen s (f y.1 (a.chart.symm y.2).2) _)
    rw [e]
    rfl
  rw [dual,raise,raise,l]

theorem regular (s : Fits S) (h : Transverse.Thin T α f) (k : Fraction α) (p : 0 < T)
    (m : z.2 ∈ a.chart.target) (e : z ∈ slab T) : AtlasHeat.Regular T α (op s f a) z := by
  apply regular_coefficients
  · have w := (h.mild_path k e).prod (CapWrite.mild_lateral k z T)
    exact w.comp ((jet_smooth s (h.at_point z) m).of_le (by simp))
  rw [dual_eq]
  apply mild_raise k e (BaseMetric.regular s k p h.toAdmissiblePeriod a z m e)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuousAt_snd.eventually (a.chart.open_target.mem_nhds m))] with y u j
  exact BaseMetric.definite s h.toAdmissiblePeriod a y j u

theorem symbol (s : Fits S) (f : BaseMetric.Path) (a : Site) :
    (op s f a).A = (operator (a.take (reference s f))).A := by
  simp only [op,dual_eq,operator,coefficients]

end Ricci5.Frozen
