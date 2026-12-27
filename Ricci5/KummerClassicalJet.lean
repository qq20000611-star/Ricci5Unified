import Ricci5.KummerRoughSchauder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Value, first derivative and second derivative in a single linear space. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice

abbrev FullJet := E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)
abbrev JetLinearForm (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ
def fullJet (v : E → E) (x : E) : FullJet :=
  (v x, fderiv ℝ v x, fderiv ℝ (fderiv ℝ v) x)

end Ricci5.Kummer.Schauder.SecondOrder
