import Ricci5.KummerPrescribedCritical
import Ricci5.KummerShiftReduction

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The shifted test on the same prescribed chart. The remaining hypotheses are a link comparison for the first step and local oscillation for the iterates. -/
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


open Metric

theorem prescribed_shift_control {c C ν : ℝ} (hc : 0 < c) (hC : 0 < C)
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
            ((M u).EulerComparison β (coreFactor c) (shiftFactor c C * a) R →
              (M u).criticalNegative a β ≤ shiftBudget (shiftFactor c C) (coreFactor c) B L * E ∧
              (M u).criticalFlux R β ≤ shiftBudget (shiftFactor c C) (coreFactor c) B L * E ∧
              ((M u).CriticalOscillation T a K ν →
              (∀ n : ℕ, (M u).WeightedEnergyBall a K (T^[n] originTriple) ∧
                (M u).NegativeBudget a K (T^[n+1] originTriple)) ∧
              (∀ n m : ℕ, (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) ≤
                q^n * (4*(L*R^60))) ∧
              ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
                (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) < ε)) := by
  obtain ⟨K₁,d,L,hk,dp,hl,get⟩ := prescribed_positive_control_density hc hC
  obtain ⟨B,t,bp,tp,est⟩ := prescribed_critical_estimates hC dp
  obtain ⟨z,zp,reg⟩ := prescribed_shift_region hc hC
  let J := shiftBudget (shiftFactor c C) (coreFactor c) B L
  have hd : 1 ≤ shiftFactor c C := le_max_left _ _
  have jp : 0 ≤ J := shiftBudget_nonneg hd (coreFactor_pos hc) bp hl
  obtain ⟨H,hp,threshold⟩ := critical_threshold jp hv
  refine ⟨max K₁ H,min d (c/4),B,L,hk.trans_le (le_max_left _ _),lt_min dp (by positivity),bp,hl,?_⟩
  intro K large
  obtain ⟨r,rp,family⟩ := get K ((le_max_left _ _).trans large)
  obtain ⟨enough,w,wp,small⟩ := threshold K ((le_max_right _ _).trans large)
  refine ⟨min r (min z (min t w)),lt_min rp (lt_min zp (lt_min tp wp)),?_⟩
  intro R hR p band
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hR.2
  obtain ⟨rz,rr⟩ := lt_min_iff.mp rt
  obtain ⟨rs,rw'⟩ := lt_min_iff.mp rr
  obtain ⟨s,M,P,fixed,all⟩ := family R ⟨hR.1,rl⟩ p band
  refine ⟨s,M,P,fixed,?_⟩
  intro u hu a v A q E
  have hu₁ : u ∈ ball (0:Labels) (d/2) :=
    ball_subset_ball (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) hu
  have hu₂ : u ∈ ball (0:Labels) (c/8) := by
    rw [show c/8 = c/4/2 by ring]
    exact ball_subset_ball (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) hu
  obtain ⟨h,hn,periods,_,_,sq,solve⟩ := all u hu₁
  have region := reg R ⟨hR.1,rz⟩ p band u hu₂ (M u) s h
  obtain ⟨sm,det,first⟩ := est R ⟨hR.1,rs⟩ p u v s (M u) A
    (fun b => (band b).2) hu₁ h hn periods
  refine ⟨h,hn,periods,region,det,sq,?_⟩
  intro g
  obtain ⟨T,eq,fix,step,_,base,bd,tail⟩ := solve g
  let β := T originTriple
  have pos := first g β ((eq originTriple β).mp rfl)
  have win := (M u).first_flux_window h hR.1 sm base pos
  refine ⟨T,eq,fix,base,pos,?_⟩
  intro rep
  have init : (M u).criticalNegative a β ≤ J*E :=
    (shifted_absorption h hR.1 (coreFactor_pos hc) hd region.1 base pos (rep.representation region)).2
  refine ⟨init,win.1.trans init,?_⟩
  intro osc
  have stay := critical_orbit h hR.1 step (fun α z => (bd α z).2.2) init enough (small R ⟨hR.1,rw'⟩) osc
  exact ⟨stay,(tail (fun k => (stay k).2)).2⟩

end Ricci5.Kummer.Forms.IndependentMarking
