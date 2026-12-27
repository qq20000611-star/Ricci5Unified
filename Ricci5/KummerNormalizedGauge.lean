import Ricci5.KummerPeriodGauge
import Ricci5.KummerJetActionLinear
import Ricci5.KummerHomotheticEquation
import Ricci5.KummerBianchiMetricScale

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Parameter-dependent homotheties of the period family. The derivative
contains the derivative of the normalization factor. The Bianchi operator
annihilates that term because the factor is spatially constant. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder LocalMetric.ShiftedSlice
open Schauder.SecondOrder.Change

def normPeriodRate (P : BackgroundScale) (A : SchauderPatch) (c : ℝ → ℝ) (u : ℝ) (x : E) : Square :=
  fun i j => deriv (fun t => c t * areaEntry P A i j (areaCoordinate t,x)) u

def NormalizedGaugeEquation {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ : ℝ}
    (c : ℝ → ℝ) (u : ℝ) (w : WeightedC2 P p ν α δ) : Prop :=
  ∀ y, ∀ x ∈ ball (p y).center δ,
    roughOne (scaledCharts (areaPath P p (areaCoordinate u)) (c u) y)
      ((p y).read P ν (WeightedC2.toForm w)) x =
    (p y).scale P ^ (ν+1) • bianchi (scaledCharts (areaPath P p (areaCoordinate u)) (c u) y)
      (normPeriodRate P (p y) c u) x

variable {P : BackgroundScale} {A : SchauderPatch} {p : Resolved → SchauderPatch}
  {ν α δ u : ℝ} {y : Resolved} {x : E}

theorem normPeriodRate_eq (sm : SmallScale P capScaleThreshold)
    (valid : A.valid P y δ) (le : δ ≤ 1/4)
    (hit : areaCoordinate u ∈ ball (1:ℝ) (1/2)) (diff : DifferentiableAt ℝ areaCoordinate u)
    {c : ℝ → ℝ} (dc : DifferentiableAt ℝ c u) (hx : x ∈ ball A.center δ) :
    normPeriodRate P A c u x =
      deriv c u • radialMetric P A (areaCoordinate u) x + c u • periodRate P A u x := by
  ext i j
  have df : DifferentiableAt ℝ (fun t => areaEntry P A i j (areaCoordinate t,x)) u :=
    ((area_rate_hasDerivAt sm valid le hit hx i j).scomp u diff.hasDerivAt).differentiableAt
  exact (dc.hasDerivAt.mul df.hasDerivAt).deriv

theorem periodRate_regular (sm : SmallScale P capScaleThreshold)
    (valid : A.valid P y δ) (le : δ ≤ 1/4)
    (hit : areaCoordinate u ∈ ball (1:ℝ) (1/2)) (diff : DifferentiableAt ℝ areaCoordinate u)
    (hx : x ∈ ball A.center δ) : EntryDiff (periodRate P A u) x := by
  intro i j
  apply ((area_rate_regular sm valid le hit hx i j).const_mul (deriv areaCoordinate u)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  exact congrArg (fun m : Square => m i j) (periodRate_eq sm valid le hit diff hz)

theorem normalized_bianchi_eq (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hit : areaCoordinate u ∈ ball (1:ℝ) (1/2)) (diff : DifferentiableAt ℝ areaCoordinate u)
    {c : ℝ → ℝ} (hc : 0 < c u) (dc : DifferentiableAt ℝ c u)
    (y : Resolved) (hx : x ∈ ball (p y).center δ) :
    bianchi (scaledCharts (areaPath P p (areaCoordinate u)) (c u) y)
        (normPeriodRate P (p y) c u) x =
      bianchi (areaPath P p (areaCoordinate u) y) (periodRate P (p y) u) x := by
  let g := areaPath P p (areaCoordinate u) y
  have reg : LocalMetric.RegularAt g x := areaPath_regular_at sm valid le hit y _ hx
  have dt := periodRate_regular sm (valid y) le hit diff hx
  have eq : normPeriodRate P (p y) c u =ᶠ[𝓝 x]
      fun z => deriv c u • g z + c u • periodRate P (p y) u z := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact normPeriodRate_eq sm (valid y) le hit diff dc hz
  funext j
  exact (bianchi_germ _ eq j).trans
    (congrFun (bianchi_variable_scale (T:=periodRate P (p y) u) reg dt hc (deriv c u)) j)

theorem normalized_gauge_iff (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (hit : areaCoordinate u ∈ ball (1:ℝ) (1/2)) (diff : DifferentiableAt ℝ areaCoordinate u)
    {c : ℝ → ℝ} (hc : 0 < c u) (dc : DifferentiableAt ℝ c u)
    (w : WeightedC2 P p ν α δ) :
    NormalizedGaugeEquation c u (c u • w) ↔ PeriodGaugeEquation u w := by
  unfold NormalizedGaugeEquation PeriodGaugeEquation
  refine forall_congr' fun y => forall_congr' fun z => forall_congr' fun hz => ?_
  rw [normalized_bianchi_eq sm valid le hit diff hc dc y hz, map_smul, SchauderPatch.read_smul]
  have h := Physical.rough_smul (areaPath P p (areaCoordinate u) y)
    ((p y).read P ν (WeightedC2.toForm w)) (c u) z
  unfold scaledCharts
  rw [rough_smul_metric _ _ _ hc]
  exact iff_of_eq (congrArg (· = _) ((congrArg ((c u)⁻¹ • ·) h).trans
    (inv_smul_smul₀ hc.ne' _)))

end Ricci5.Kummer.RealGeometry
