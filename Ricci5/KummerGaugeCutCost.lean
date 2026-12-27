import Ricci5.KummerCutCaccioppoli

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Subtract an arbitrary exact one-form before estimating the integrated boundary term. -/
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


variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool} {b : RealCovector}
  {f u : Resolved → ℝ}

theorem gauge_cut_flux (h : M.Realizes p s) (det : M.densityClose)
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (hb : SmoothCovector b)
    (hu : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ u) (r : ℝ) :
    (r-1) * (∫ y, M.cutEnergyFlux (fun z => f z * f z) b y ∂flatMeasure) ≤
      2 * (∫ y, f y * f y * M.positiveEnergy b y ∂flatMeasure) +
      4*r^2 * (∫ y, M.cutCost f (b - scalarDifferential M.atlas u) y ∂flatMeasure) := by
  let a := scalarDifferential M.atlas u
  have ha : SmoothCovector a := scalarDifferential_smooth M.atlas hu
  have hz : ClosedCovector a := scalarDifferential_closed M.atlas hu
  have pos : M.positiveEnergy (b-a) = M.positiveEnergy b := by
    funext y
    unfold positiveEnergy planeCoeff a
    rw [M.paired_gauge M.atlas hu hb]
  have neg : M.negativeEnergy (b-a) = M.negativeEnergy b := by
    funext y
    have eq : M.negativePart a y = 0 := by
      simp only [negativePart,positivePart,planeCoeff,hz (M.atlas.frame y),
        (M.paired_kernel_iff ha).mpr hz,Pi.zero_apply,Matrix.mulVec_zero,map_zero,sub_zero]
    rw [negativeEnergy,negativeEnergy,M.negativePart_sub hb ha,eq,sub_zero]
  have le := cut_caccioppoli h det hf (smoothCovector_sub hb ha) r
  have hf₂ : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun y => f y * f y) := hf.mul hf
  rw [pos,neg,(M.localized_negative h hf₂ hb).2] at le
  unfold a at le
  linarith only [le]

def gaugeCost (M : IndependentMarking) (f : Resolved → ℝ) (β : SmoothPotentialTriple)
    (u : Fin 3 → Resolved → ℝ) :=
  ∑ i, ∫ y, M.cutCost f (β.val i - scalarDifferential M.atlas (u i)) y ∂flatMeasure

theorem triple_gauge_flux (h : M.Realizes p s) (det : M.densityClose)
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (β : SmoothPotentialTriple)
    {U : Fin 3 → Resolved → ℝ} (hu : ∀ i, ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (U i)) (r : ℝ) :
    (r-1) * (∫ y, M.tripleFlux (fun z => f z * f z) β y ∂flatMeasure) ≤
      2 * (∫ y, f y * f y * M.positiveTotal β y ∂flatMeasure) +
      4*r^2 * M.gaugeCost f β U := by
  have hf₂ : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun y => f y * f y) := hf.mul hf
  have ip (i) : Integrable (fun y => f y * f y * M.positiveEnergy (β.val i) y) flatMeasure :=
    (hf₂.continuous.mul (M.positiveEnergy_continuous h (β.property i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [tripleFlux,positiveTotal,Finset.mul_sum,gaugeCost]
  rw [integral_finsetSum _ (fun i _ => (M.localized_negative h hf₂ (β.property i)).1),
    integral_finsetSum _ (fun i _ => ip i),Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => gauge_cut_flux h det hf (β.property i) (hu i) r

end Ricci5.Kummer.Forms.IndependentMarking
