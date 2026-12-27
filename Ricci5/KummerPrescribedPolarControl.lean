import Ricci5.KummerPolarEnergy
import Ricci5.KummerPrescribedShiftControl

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! First-step control from the local, unweighted comparison and the intrinsic link estimate. -/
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


open Metric Ricci5.EguchiHanson

theorem prescribed_polar_control {c C ν : ℝ} (hc : 0 < c) (hC : 0 < C)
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
            ((M u).LocalTangential β →
              (∀ᵐ i ∂(M u).radialSum, linkAdmissible ((M u).tipPull β i)) →
              (M u).criticalNegative a β ≤ shiftBudget (shiftFactor c C) (coreFactor c) B L * E ∧
              (M u).criticalFlux R β ≤ shiftBudget (shiftFactor c C) (coreFactor c) B L * E ∧
              ((M u).CriticalOscillation T a K ν →
              (∀ n : ℕ, (M u).WeightedEnergyBall a K (T^[n] originTriple) ∧
                (M u).NegativeBudget a K (T^[n+1] originTriple)) ∧
              (∀ n m : ℕ, (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) ≤
                q^n * (4*(L*R^60))) ∧
              ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
                (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) < ε)) := by
  obtain ⟨K₀,d,B,L,hk,dp,bp,lp,family⟩ := prescribed_shift_control hc hC hv
  refine ⟨K₀,d,B,L,hk,dp,bp,lp,?_⟩
  intro K large
  obtain ⟨r,rp,chart⟩ := family K large
  refine ⟨r,rp,?_⟩
  intro R hR p band
  obtain ⟨s,M,P,fixed,all⟩ := chart R hR p band
  refine ⟨s,M,P,fixed,?_⟩
  intro u hu a v A q E
  obtain ⟨h,hn,periods,region,det,sq,solve⟩ := all u hu
  refine ⟨h,hn,periods,region,det,sq,?_⟩
  intro g
  obtain ⟨T,eq,fix,base,pos,step⟩ := solve g
  refine ⟨T,eq,fix,base,pos,?_⟩
  intro loc ang
  have hd : 0 < shiftFactor c C := one_pos.trans_le (le_max_left _ _)
  exact step ((local_euler_tests h loc (mul_pos hd (pow_pos hR.1 8)) ang).comparison region)

end Ricci5.Kummer.Forms.IndependentMarking
