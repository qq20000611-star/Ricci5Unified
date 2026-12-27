import Ricci5.KummerCutRegular
import Ricci5.KummerRoughDifferences
import Ricci5.KummerBackgroundSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Stability and uniqueness for every smooth solution on the actual
small cutoff background. No solvability assertion is used. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
open MetricBounds
namespace CutMetric
open HodgeAffine
variable {P : BackgroundScale} {b : Tip} {i : Bool}

variable {ν α : ℝ} {v w f g : OneForm}

theorem regular_geometry (P : BackgroundScale) : RegularGeometry (geometry P) :=
  ⟨fun _ _ => regular_cap P, fun _ _ => regular_annulus P, fun x _ _ => regular_flat x⟩

theorem Equation.sub (ev : Equation P v f) (ew : Equation P w g)
    (sv : SmoothInCharts v) (sw : SmoothInCharts w) : Equation P (v-w) (f-g) := by
  have e := ev.physical.sub ew.physical (regular_geometry P) sv sw
  exact ⟨e.cap.equation,e.cone.equation,e.exterior.equation⟩

theorem uniqueness :
    ∃ ε : ℝ, 0<ε ∧ ∀ Q : BackgroundScale, SmallScale Q ε →
      ∀ {u v w : OneForm}, Equation Q v u → Equation Q w u →
        SmoothInCharts v → SmoothInCharts w → v=w := by
  obtain ⟨ε,he,H⟩ := no_kernel
  refine ⟨ε,he,?_⟩
  intro Q small u v w ev ew sv sw
  have d := ev.sub ew sv sw
  rw [sub_self] at d
  exact sub_eq_zero.mp (H Q small _ d (sv.sub sw))

theorem stability (lo : 0<ν) (hi : ν<2) (ha : 0<α) (hb : α<1) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ Q : BackgroundScale, SmallScale Q ε →
      ∀ {u v f g : OneForm}, Equation Q u f → Equation Q v g →
      SmoothInCharts u → SmoothInCharts v → ∀ (sf : SmoothInCharts f) (sg : SmoothInCharts g),
        supSize (geometry Q) ν (u-v) ≤ C * sourceSize Q lo ha hb (sf.sub sg) := by
  obtain ⟨ε,C,he,hc,H⟩ := uniform_smooth lo hi ha hb
  exact ⟨ε,C,he,hc,fun Q small _ _ _ _ ev ew sv sw sf sg =>
    H Q small (ev.sub ew sv sw) (sv.sub sw) (sf.sub sg)⟩

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
