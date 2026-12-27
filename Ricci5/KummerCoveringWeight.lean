import Ricci5.KummerBarrierRadius
import Ricci5.KummerMarkBand
import Ricci5.KummerChartPresentation

/-! # Continuous size factor on cap and ordinary charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm Kummer.CapMetric
open ALE (Spin)

variable [FlatShape]

def weight (i : ChartIndex) (v : Spin) (p : C2) : ℝ :=
  match i with
  | .cap _ _ => Mark.scale v + Barrier.root (fibreSquare p)
  | .window _ => 1

omit [FlatShape] in
theorem weight_pos {v : Spin} (h : Mark.Band v) (i : ChartIndex) (p : C2) :
    0 < weight i v p := by
  cases i with
  | window => exact one_pos
  | cap => exact add_pos_of_pos_of_nonneg h.scale_pos (Real.sqrt_nonneg _)

end Ricci5.Covering
