import Ricci5.KummerAreaGauge
import Ricci5.KummerAreaCoordinate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The gauge equation in the additive period coordinate. The metric
rate is taken by differentiating the actual family in this coordinate
before applying the covariant Bianchi operator. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder LocalMetric.ShiftedSlice

def periodRate (P : BackgroundScale) (A : SchauderPatch) (u : ℝ) (x : E) : Square :=
  fun i j => deriv (fun t => areaEntry P A i j (areaCoordinate t,x)) u

def PeriodGaugeEquation {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ : ℝ}
    (u : ℝ) (w : WeightedC2 P p ν α δ) : Prop :=
  ∀ y, ∀ x ∈ ball (p y).center δ,
    roughOne (areaPath P p (areaCoordinate u) y) ((p y).read P ν (WeightedC2.toForm w)) x =
      (p y).scale P ^ (ν+1) •
        bianchi (areaPath P p (areaCoordinate u) y) (periodRate P (p y) u) x

variable {P : BackgroundScale} {A : SchauderPatch} {p : Resolved → SchauderPatch}
  {ν α δ u : ℝ} {y : Resolved} {x : E}

theorem periodRate_eq (sm : SmallScale P capScaleThreshold)
    (valid : A.valid P y δ) (le : δ ≤ 1/4)
    (hit : areaCoordinate u ∈ ball (1:ℝ) (1/2)) (diff : DifferentiableAt ℝ areaCoordinate u)
    (hx : x ∈ ball A.center δ) :
    periodRate P A u x = deriv areaCoordinate u • areaRate P A (areaCoordinate u) x := by
  ext i j
  exact ((area_rate_hasDerivAt sm valid le hit hx i j).scomp u diff.hasDerivAt).deriv

theorem period_bianchi_eq (sm : SmallScale P capScaleThreshold)
    (valid : A.valid P y δ) (le : δ ≤ 1/4)
    (hit : areaCoordinate u ∈ ball (1:ℝ) (1/2)) (diff : DifferentiableAt ℝ areaCoordinate u)
    (hx : x ∈ ball A.center δ) (g : MetricField) :
    bianchi g (periodRate P A u) x =
      deriv areaCoordinate u • bianchi g (areaRate P A (areaCoordinate u)) x := by
  apply bianchi_scale_germ Filter.EventuallyEq.rfl
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  exact periodRate_eq sm valid le hit diff hz

theorem period_gauge_smul (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hit : areaCoordinate u ∈ ball (1:ℝ) (1/2)) (diff : DifferentiableAt ℝ areaCoordinate u)
    {w : WeightedC2 P p ν α δ} (eq : RadialGaugeEquation (areaCoordinate u) w) :
    PeriodGaugeEquation u (deriv areaCoordinate u • w) := by
  intro z v hv
  rw [map_smul, SchauderPatch.read_smul, period_bianchi_eq sm (valid z) le hit diff hv]
  have h := rough_smul (areaPath P p (areaCoordinate u) z)
    ((p z).read P ν (WeightedC2.toForm w)) (deriv areaCoordinate u) v
  rw [eq z v hv, smul_comm] at h
  exact h

end Ricci5.Kummer.RealGeometry

