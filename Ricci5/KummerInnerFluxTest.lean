import Ricci5.KummerFirstPatchTest
import Ricci5.KummerGaugeCutCost

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A sufficient gauge-optimized criterion for the inner flux in FirstPatchTest. -/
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

open RealGeometry.GaugeWeight (radiusAt radius_lower)


theorem inner_flux_of_gaugeCost {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {β : SmoothPotentialTriple}
    {a K : ℝ} (pos : ∀ z, (physicalWeight a z)^2 * M.positiveTotal β z ≤
      9/128*(K*errorSize a)^2) (y : Resolved) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f)
    (bounds : ∀ z, f z * f z ∈ Icc (0:ℝ) 1)
    (comp : ∀ z, 0 < f z * f z → (physicalWeight a y)^2 ≤ 2*(physicalWeight a z)^2)
    {U : Fin 3 → Resolved → ℝ} (hu : ∀ i, ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (U i))
    (cost : (physicalWeight a y)^2 * M.gaugeCost f β U ≤
      (∫ z, f z * f z ∂flatMeasure) * (K*errorSize a)^2 / 8192) :
    (physicalWeight a y)^2 * (∫ z, M.tripleFlux (fun x => f x * f x) β z ∂flatMeasure) ≤
      (∫ z, f z * f z ∂flatMeasure) * (K*errorSize a)^2 / 32 := by
  have hf₂ : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun z => f z * f z) := hf.mul hf
  have ct : Continuous (M.positiveTotal β) :=
    continuous_finsetSum _ fun i _ => M.positiveEnergy_continuous h (β.property i)
  have ip : Integrable (fun z => f z * f z * M.positiveTotal β z) flatMeasure :=
    (hf₂.continuous.mul ct).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have up : (∫ z, f z * f z ∂flatMeasure) * (-(9/64*(K*errorSize a)^2)) ≤
      (-(physicalWeight a y)^2) * (∫ z, f z * f z * M.positiveTotal β z ∂flatMeasure) := by
    apply test_average hf₂ bounds ip
    intro z hz
    have pp : 0 ≤ M.positiveTotal β z := Finset.sum_nonneg fun i _ => (M.energy_signs h _ _).1
    linarith only [mul_le_mul_of_nonneg_right (comp z hz) pp,pos z]
  have g := mul_le_mul_of_nonneg_left (triple_gauge_flux h det hf β hu 20)
    (sq_nonneg (physicalWeight a y))
  have nn : 0 ≤ (∫ z, f z * f z ∂flatMeasure) := integral_nonneg fun z => mul_self_nonneg _
  linarith only [g,up,cost,mul_nonneg nn (sq_nonneg (K*errorSize a))]

end Ricci5.Kummer.Forms.IndependentMarking
