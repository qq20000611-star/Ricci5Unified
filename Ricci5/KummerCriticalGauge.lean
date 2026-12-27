import Ricci5.KummerCutAbsorption

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! One global gauge integral, with a relative error absorbed in the negative energy. -/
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


variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
  {R B L D : ℝ} {β : SmoothPotentialTriple}

theorem triple_plane_flux (h : M.Realizes p s)
    (he : ∀ y, |(M.wedgeDensity y).det-1| ≤ 1/8)
    {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (β : SmoothPotentialTriple)
    {U : Fin 3 → Resolved → ℝ} (hu : ∀ i, ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (U i)) :
    (∫ y, M.tripleFlux (fun z => f z * f z) β y ∂flatMeasure) ≤
      9 * (∫ y, f y * f y * M.positiveTotal β y ∂flatMeasure) +
      6 * M.gaugeCost f β U := by
  have hf₂ : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun y => f y * f y) := hf.mul hf
  have ip (i) : Integrable (fun y => f y * f y * M.positiveEnergy (β.val i) y) flatMeasure :=
    (hf₂.continuous.mul (M.positiveEnergy_continuous h (β.property i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [tripleFlux,positiveTotal,Finset.mul_sum,gaugeCost]
  rw [integral_finsetSum _ (fun i _ => (M.localized_negative h hf₂ (β.property i)).1),
    integral_finsetSum _ (fun i _ => ip i),Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have e := gauge_plane_integral h he hf (β.property i) (hu i)
  rw [(M.localized_negative h hf₂ (β.property i)).2] at e
  linarith only [e]

def CriticalGaugeBound (M : IndependentMarking) (R D : ℝ) (β : SmoothPotentialTriple) : Prop :=
  ∃ U : Fin 3 → Resolved → ℝ, (∀ i, ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (U i)) ∧
    M.gaugeCost (criticalCut R) β U ≤ M.criticalNegative (R^8) β / 8 + D*(errorSize (R^8))^2

theorem critical_absorption (h : M.Realizes p s) (hr : 0 < R)
    (sm : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (criticalCut R))
    (he : ∀ y, |(M.wedgeDensity y).det-1| ≤ 1/8)
    (base : M.energyGap β originTriple ≤ L*R^60)
    (pos : (∫ y, criticalWeight (R^8) y * M.positiveTotal β y ∂flatMeasure) ≤
      B*(errorSize (R^8))^2) (cost : M.CriticalGaugeBound R D β) :
    M.criticalNegative (R^8) β ≤ 4*(10*B+L+6*D)*(errorSize (R^8))^2 := by
  obtain ⟨U,hu,bd⟩ := cost
  have cf : Continuous (fun y => criticalCut R y * criticalCut R y) :=
    sm.continuous.mul sm.continuous
  have cp : Continuous (M.positiveTotal β) :=
    continuous_finsetSum _ fun i _ => M.positiveEnergy_continuous h (β.property i)
  have pn (y) : 0 ≤ M.positiveTotal β y := Finset.sum_nonneg fun i _ => (M.energy_signs h _ _).1
  have le := (weighted_test_le cf cp hr pn (criticalCut_le hr)).trans pos
  have up := (M.first_flux_window h hr sm base pos).2
  unfold criticalFlux at up
  linarith only [bd,le,up,triple_plane_flux h he sm β hu]

end Ricci5.Kummer.Forms.IndependentMarking
