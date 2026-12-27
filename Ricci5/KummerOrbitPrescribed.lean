import Ricci5.KummerOrbitSolution

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! On the prescribed family the oscillation estimate suffices for a weak energy limit. -/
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


open Metric
theorem prescribed_energy_solution {c C ν : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hv : 0 < ν) :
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
            ((M u).CriticalOscillation T a K ν →
              (∀ n : ℕ, (M u).WeightedEnergyBall a K (T^[n] originTriple) ∧
                (M u).NegativeBudget a K (T^[n+1] originTriple)) ∧
              (∀ n m : ℕ, (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) ≤
                q^n * (4*(L*R^60))) ∧
              ∃ X, (M u).EnergySolution A a K q (4*(L*R^60))
                (fun n => T^[n] originTriple) X) := by
  obtain ⟨K₀,d,B,L,hk,hd,hb,hl,get⟩ := prescribed_first_control hc hC hv
  refine ⟨K₀,d,B,L,hk,hd,hb,hl,?_⟩
  intro K hK
  obtain ⟨r,hr,fam⟩ := get K hK
  refine ⟨r,hr,?_⟩
  intro R hR p band
  obtain ⟨s,M,P,fixed,all⟩ := fam R hR p band
  refine ⟨s,M,P,fixed,?_⟩
  intro u hu a v A q E
  obtain ⟨h,hn,periods,region,det,sq,solve⟩ := all u hu
  refine ⟨h,hn,periods,region,det,sq,?_⟩
  intro g
  obtain ⟨T,eq,fix,base,pos,neg,flux,more⟩ := solve g
  refine ⟨T,eq,fix,base,pos,neg,flux,?_⟩
  intro osc
  obtain ⟨stay,tail,_⟩ := more osc
  refine ⟨stay,tail,?_⟩
  have dd : (M u).densityClose := fun y => (det y).trans (by norm_num)
  apply (M u).energy_solution h dd hn (g:=g) (pow_pos hR.1 8)
    (by positivity) sq (by positivity) _ _ (fun n => (stay n).1) tail
  intro n
  apply (eq _ _).mp
  rw [iterate_succ_apply']

end Ricci5.Kummer.Forms.IndependentMarking
