import Ricci5.KummerOrbitCriticalField

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instCriticalSeedTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem scale_field_seed {d θ : ℝ} (hd : 0 < d) (D : ℝ) (hp : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ScaleChart d D, b.small → b.width θ →
    ∀ {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
      {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {S : Set Labels}
      {u : Labels}, VariationData M A T P S → ∀ c : InnerCover M S,
    CommonSite M S b.site → ∀ r ∈ Ioo (0:ℝ) (1/2), u ∈ S → b.M = M u → b.A = A u →
    ∀ Y : ChartField, FieldApprox M S Y → ContinuousOn (Y b.site) modeBall →
    ∀ {R k J K q E H : ℝ}, b.a = R^8 →
    b.M.PointwiseSolution b.A (R^8) K q E H (correctionOrbit T u) →
    0 < R → 0 < k → 1 ≤ J → b.M.ShiftRegion k (J*R^8) R →
    |K*gain (R^8)| ≤ 1/8 → criticalRate J * (K*gain (R^8))^2 ≤ 1/4 →
    ∀ g : Resolved → ℝ, Integrable g flatMeasure →
    (∀ y, ‖siteSymbol M A T u (c.site y) ((c.site y).coord y)
      (Y (c.site y) ((c.site y).coord y))‖^2 ≤ g y) →
    ∀ N : ℝ, (∫ y, rowWeight J k R y * g y ∂flatMeasure) ≤ N * errorSize b.a ^ 2 →
    (∫ x in closedBall (0:C2) r, ‖Y b.site x‖^2 ∂windowHaar) ≤ C*N*b.weight^2 := by
  obtain ⟨G,gp,hG⟩ := ScaleChart.critical_mass hd D hp
  refine ⟨G*720,by positivity,?_⟩
  intro b sm wide M A P T S u data c act r hr hu em ea Y hy ct R k J K q E H er sol rp kp jp reg small tiny g gi src N bd
  have real := b.h
  have det := b.det
  have hn := b.hn
  rw [em] at real det reg sol
  rw [ea] at hn sol
  have l := data.critical_field c b.site act hr hu hy ct sol real det hn rp kp jp reg
    small tiny gi src (sq_nonneg (physicalWeight b.a b.y)) gp.le (by
      rw [← em,← er]
      exact fun v hv cv => hG b sm wide v hv cv r hr)
  have z := l.trans (mul_le_mul_of_nonneg_left bd (by positivity))
  rw [ScaleChart.weight,div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos (physicalWeight_pos b.ha _) 2)]
  linarith only [z]

end Ricci5.Kummer.Forms.IndependentMarking
