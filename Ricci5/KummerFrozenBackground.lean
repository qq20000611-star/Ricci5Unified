import Ricci5.KummerTestZoneEquation

/-! # A genuine product reference metric at each fixed value of the period -/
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

def model (s : Fits S) (v : Spin) : Tensor := reference s (fun _ _ => v)

omit [FlatShape] in
theorem constant (h : Mark.Band v) (T α : ℝ) :
    BaseMetric.AdmissiblePeriod T α (fun _ _ => v) :=
  ⟨fun _ _ => h,fun _ _ => rfl,fun _ _ _ => Second.const _⟩

theorem admissible (s : Fits S) (h : Mark.Band v) (k : Fraction α) (p : 0 < T) :
    Admissible T α (model s v) :=
  BaseMetric.parabolic s (constant h _ _) k p

theorem symmetric (s : Fits S) (h : Mark.Band v) : ProductAtlas.Symmetric (model s v) :=
  BaseMetric.symmetric s (constant h 1 1)

def table (s : Fits S) (a : Site) (p : Spin × E) :=
  live (a.take (model s p.1)) (0,p.2)

theorem table_eq (s : Fits S) (a : Site) (z : Y) (v : Spin) :
    table s a (v,z.2) = live (a.take (model s v)) z := rfl

theorem active (s : Fits S) (h : Mark.Band v) (m : x ∈ BaseMetric.domain S a) :
    table s a (v,x) = BaseMetric.localBase S v a (lateral x) :=
  BaseMetric.read_reference (z:=(0,x)) (f:=fun _ _ => v) s h m

end Ricci5.Frozen
