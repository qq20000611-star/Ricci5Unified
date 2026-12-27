import Ricci5.KummerOrbitOuterWeight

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

/-- Uniform constants for all relative parameters, directions and accepted
prefixes. The high order estimates in this statement concern the first step. -/
theorem prescribed_exterior_solution {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ (H G : ℕ → ℝ) (D : ℝ), (∀ m, 0 < H m) ∧ (∀ m, 0 < G m) ∧ 0 < D ∧
    ∃ (S : Finset Resolved) (δ₀ : ℝ), 0 < δ₀ ∧ ∀ δ ∈ Ioc (0:ℝ) δ₀,
    CoversBoxes S δ ∧
    ∃ K₀ d B L : ℝ, 0 < K₀ ∧ 0 < d ∧ 0 ≤ B ∧ 0 ≤ L ∧ ∀ K ≥ K₀, ∃ r : ℝ, 0 < r ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) (d/2),
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        let q := 4*(K*gain a)^2
        let E := (errorSize a)^2
        (M u).Realizes (relativePeriod a p v) s ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        (∀ b side i, (∫ z : ℂ, (M u).axisDensity (A i) b side z) = relativePeriod a p u b i) ∧
        (M u).ShiftRegion (coreFactor c) (shiftFactor c C * a) R ∧
        (∀ y, |((M u).wedgeDensity y).det-1| ≤ 1/8) ∧ q < 1/16 ∧
        ∀ g : GaugeMetric,
          ∃ T : SmoothPotentialTriple → SmoothPotentialTriple,
            let β := T originTriple
            (∀ α γ, T α = γ ↔ (M u).SolvesBalanceStep g A α γ) ∧
            (∀ α, T α = α ↔ (∀ i, (M u).weightedCodifferential g (α.val i) = 0) ∧
              ∀ y, (M u).correctedGram A α.val y = 1 ∧ ((M u).linearRows A α.val y)ᵀ = (M u).linearRows A α.val y) ∧
            (M u).energyGap β originTriple ≤ L*R^60 ∧
            (∫ y, criticalWeight a y * (M u).positiveTotal β y ∂flatMeasure) ≤ B*E ∧
            (M u).criticalNegative a β ≤ shiftBudget (shiftFactor c C) (coreFactor c) B L * E ∧
            (M u).criticalFlux R β ≤ shiftBudget (shiftFactor c C) (coreFactor c) B L * E ∧
            (∀ m, (M u).FirstWindowBound β m (H m * (L*R^60))) ∧
            (∀ m, (M u).FirstOuterWeight β R m (Real.sqrt (G m * L))) ∧
            (M u).ExteriorEstimate T R K L (closedBall (0:C2) 2) exteriorCut D ∧
            ((M u).PeakOrbit T a K δ S →
              (∀ n : ℕ, (M u).WeightedEnergyBall a K (T^[n] originTriple) ∧
                (M u).NegativeBudget a K (T^[n+1] originTriple)) ∧
              (∀ n m : ℕ, (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) ≤
                q^n * (4*(L*R^60))) ∧
              ∃ X, (M u).EnergySolution A a K q (4*(L*R^60))
                (fun n => T^[n] originTriple) X) := by
  obtain ⟨G,gp,outer⟩ := first_outer_weight
  obtain ⟨H,hp,first⟩ := all_first_windows
  have sup : tsupport (exteriorCut : C2 → ℝ) ⊆ closedBall (0:C2) 2 :=
    exteriorCut.tsupport_eq.subset
  obtain ⟨D,dp,est⟩ := exterior_estimate (isCompact_closedBall _ _) exteriorCut.contDiff sup
  obtain ⟨S,δ₀,hδ,get⟩ := prescribed_peak_solution hc hC
  refine ⟨H,G,D,hp,gp,dp,S,δ₀,hδ,?_⟩
  intro δ small
  obtain ⟨cov,K₀,d,B,L,hk,hd,hb,hl,fam⟩ := get δ small
  refine ⟨cov,K₀,d,B,L,hk,hd,hb,hl,?_⟩
  intro K large
  obtain ⟨r,rp,all⟩ := fam K large
  obtain ⟨t,tp,localEst⟩ := est K
  refine ⟨min r t,lt_min rp tp,?_⟩
  intro R hR p band
  obtain ⟨rr,rt⟩ := lt_min_iff.mp hR.2
  obtain ⟨s,M,P,atlas,info⟩ := all R ⟨hR.1,rr⟩ p band
  refine ⟨s,M,P,atlas,?_⟩
  intro u hu
  obtain ⟨h,hn,periods,reg,det,q,solve⟩ := info u hu
  have dd : (M u).densityClose := fun y => (det y).trans (by norm_num)
  refine ⟨h,hn,periods,reg,det,q,?_⟩
  intro g
  obtain ⟨T,eq,fix,base,pos,neg,flux,limit⟩ := solve g
  refine ⟨T,eq,fix,base,pos,neg,flux,?_,?_,?_,limit⟩
  · exact first (M u) h dd ((eq _ _).mp rfl) base
  · exact outer (M u) h dd ((eq _ _).mp rfl) hR.1 hl base
  · exact localEst R ⟨hR.1,rt⟩ (M u) h dd _ hn g T (fun _ => (eq _ _).mp rfl) L hl base

end Ricci5.Kummer.Forms.IndependentMarking
