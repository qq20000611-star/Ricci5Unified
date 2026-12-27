import Ricci5.KummerPeriodGauge
import Ricci5.KummerMetricSolver

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniqueness for the additive-period equation is a consequence of
injectivity of the actual normalized operator, even at a point where
one has no lower bound on a change-of-parameter derivative. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

theorem period_gauge_unique {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ u : ℝ} {A : WeightedC2 P p ν α δ →L[ℝ] TestSource P ν α}
    {T : TestSource P ν α →L[ℝ] WeightedC2 P p ν α δ}
    (act : ∀ f v, MetricEquation (areaPath P p (areaCoordinate u)) v f ↔ A v = f)
    (inv : ∀ f v, A v = f ↔ v = T f) {w : WeightedC2 P p ν α δ}
    (sol : PeriodGaugeEquation u w) (v : WeightedC2 P p ν α δ) :
    PeriodGaugeEquation u v ↔ v = w := by
  refine ⟨fun eq => ?_,fun h => h.symm ▸ sol⟩
  have e := (act (A w) w).mpr rfl
  have hv : MetricEquation (areaPath P p (areaCoordinate u)) v (A w) :=
    fun y x hx => (eq y x hx).trans ((sol y x hx).symm.trans (e y x hx))
  exact ((inv (A w) v).mp ((act (A w) v).mp hv)).trans ((inv (A w) w).mp rfl).symm

end Ricci5.Kummer.RealGeometry
