import Ricci5.KummerSchauderCover
import Ricci5.KummerPatchPointwise

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform control of smooth approximating solutions in weighted
supremum, with a possibly nonuniform bound on their smooth data.
The datum at the limit is measured in the original exponent. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder
namespace CutMetric

structure UnitLimit (P : BackgroundScale) (ν α : ℝ) (u f : OneForm) : Prop where
  charts : SourceCharts P ν α f 1
  approx : ∃ (A : ℝ) (w z : ℕ → OneForm), 0 < A ∧
    (∀ j, Equations (geometry P) (w j) (z j)) ∧
    (∀ j, atWeight (geometry P) ν (w j) 1) ∧
    (∀ j, Normalized P ν α (A⁻¹ • w j) (A⁻¹ • z j)) ∧
    (∀ y : Resolved, ∀ X : SurfaceTangent y, Tendsto (fun j => w j y X) atTop (𝓝 (u y X))) ∧
    ∀ y : Resolved, ∀ X : SurfaceTangent y, Tendsto (fun j => z j y X) atTop (𝓝 (f y X))

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
