import Ricci5.KummerResponseMetric
import Ricci5.KummerAdditivePhysical

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual pulled-back metric rate, including its constant-volume
factor. The residual is computed before any Ricci-flat approximation. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight
local notation "∞" => (⊤ : ℕ∞)
variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ m ρ C : ℝ}
    {hm : 0 < m} {L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] WeightedC2 P p ν α δ}
    {u : Tip → ℝ} {y : Resolved} {x : E}
open LocalMetric.OrthogonalSlice (fibreRicci)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → Tip → ℝ} {z : X}

theorem CutResponse.path (s : CutResponse hm ρ C L)
    (hu : φ z ∈ ball (0:Tip → ℝ) ρ) (reg : DifferentiableAt ℝ φ z) (d : X) :
    let w := responseForm L φ z d
    let u := φ z
    let h := fderiv ℝ φ z d
    (∀ v, AdditiveGaugeEquation m u h v ↔ v = w) ∧
    ‖w‖ ≤ C * P.a^(ν+1) * ‖h‖ ∧ AdditiveOverlapLaw m u h w ∧
    ∀ y, ContDiffOn ℝ ∞ (additiveShift m u w y) (ball (p y).center (δ/2)) ∧
    ∀ x ∈ ball (p y).center δ,
      (roughOne (additiveCharts m P p u y) (chartGauge w y) x =
        bianchi (additiveCharts m P p u y) (pathMetricRate m P p φ z d y) x) ∧
      ∀ j : I, bianchi (additiveCharts m P p u y)
        (pathMetricRate m P p φ z d y - raisedLie (additiveCharts m P p u y)
          (chartGauge w y)) x j =
        -∑ i, fibreRicci (additiveCharts m P p u y) x i j * additiveShift m u w y x i := by
  intro w a h
  have nb := isOpen_ball.mem_nhds hu
  have dc := (s.factor.contDiffAt nb).differentiableAt (by simp)
  have ds := (s.scales.contDiffAt nb).differentiableAt (by simp)
  have eq : AdditiveGaugeEquation m a h w := (s.unique a hu h w).mpr rfl
  refine ⟨s.unique a hu h,responseForm_bound (s.bound a hu) d,
    additive_overlap_law hm s.small s.valid s.radius s.size
      (Filter.eventually_of_mem nb s.hits) dc ds h w,?_⟩
  intro y
  refine ⟨s.spatial a hu h y,?_⟩
  intro x hx
  have g : pathMetricRate m P p φ z d y =ᶠ[𝓝 x]
      tipMetricRate P p (additiveFactor m P) (additiveScales m P) a h y :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ hv => s.metric_rate hu reg d hv
  constructor
  · rw [additive_chart_equation eq (s.valid y) hx]
    funext j
    exact (bianchi_germ _ g j).symm
  · intro j
    exact (bianchi_germ _ (g.sub EventuallyEq.rfl) j).trans
      (additive_horizontal_residual hm s.small s.valid s.size (s.hits a hu) dc ds eq y x hx j)

end Ricci5.Kummer.RealGeometry
