import Ricci5.KummerCriticalOrbit

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Single-multiplier reduction on one common chart of prescribed periods. -/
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

theorem prescribed_critical_control {c C ν D : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hv : 0 < ν) (hd : 0 ≤ D) :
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
        ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (criticalCut R) ∧
        (∀ y, |((M u).wedgeDensity y).det-1| ≤ 1/8) ∧ q < 1/16 ∧
        ∀ g : GaugeMetric,
          ∃ T : SmoothPotentialTriple → SmoothPotentialTriple,
            let β := T originTriple
            (∀ α γ, T α = γ ↔ (M u).SolvesBalanceStep g A α γ) ∧
            (∀ α, T α = α ↔ (∀ i, (M u).weightedCodifferential g (α.val i) = 0) ∧
              ∀ y, (M u).correctedGram A α.val y = 1 ∧ ((M u).linearRows A α.val y)ᵀ = (M u).linearRows A α.val y) ∧
            (M u).energyGap β originTriple ≤ L*R^60 ∧
            (∫ y, criticalWeight a y * (M u).positiveTotal β y ∂flatMeasure) ≤ B*E ∧
            (M u).criticalFlux R β ≤ (M u).criticalNegative a β ∧
            (M u).criticalNegative a β ≤ (M u).criticalFlux R β + (B+L)*E ∧
            ((M u).CriticalGaugeBound R D β → (M u).criticalNegative a β ≤ 4*(10*B+L+6*D)*E) ∧
            (∀ α, (M u).WeightedEnergyBall a K α →
              (M u).criticalNegative a (T α) ≤ 2*(M u).criticalNegative a β + 8*K^4*R^(13/2:ℝ)*E) ∧
            (((M u).criticalFlux R β ≤ D*E ∨ (M u).CriticalGaugeBound R D β) →
              (M u).CriticalOscillation T a K ν →
              (∀ n : ℕ, (M u).WeightedEnergyBall a K (T^[n] originTriple) ∧
                (M u).NegativeBudget a K (T^[n+1] originTriple)) ∧
              (∀ n m : ℕ, (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) ≤
                q^n * (4*(L*R^60))) ∧
              ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
                (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) < ε) := by
  obtain ⟨K₁,d,L,hk,dp,hl,get⟩ := prescribed_positive_control_density hc hC
  obtain ⟨B,t,bp,tp,est⟩ := prescribed_critical_estimates hC dp
  let J := 4*(10*B+L+6*D)
  have jp : 0 ≤ J := by unfold J; positivity
  obtain ⟨H,hp,threshold⟩ := critical_threshold jp hv
  refine ⟨max K₁ H,d,B,L,hk.trans_le (le_max_left _ _),dp,bp,hl,?_⟩
  intro K large
  obtain ⟨r,rp,family⟩ := get K ((le_max_left _ _).trans large)
  obtain ⟨enough,w,wp,small⟩ := threshold K ((le_max_right _ _).trans large)
  refine ⟨min r (min t w),lt_min rp (lt_min tp wp),?_⟩
  intro R hR p band
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hR.2
  obtain ⟨rs,rw'⟩ := lt_min_iff.mp rt
  obtain ⟨s,M,P,fixed,all⟩ := family R ⟨hR.1,rl⟩ p band
  refine ⟨s,M,P,fixed,?_⟩
  intro u hu a v A q E
  obtain ⟨h,hn,periods,_,_,sq,solve⟩ := all u hu
  obtain ⟨sm,det,first⟩ := est R ⟨hR.1,rs⟩ p u v s (M u) A
    (fun b => (band b).2) hu h hn periods
  refine ⟨h,hn,periods,sm,det,sq,?_⟩
  intro g
  obtain ⟨T,eq,fix,step,_,base,bd,tail⟩ := solve g
  let β := T originTriple
  have pos := first g β ((eq originTriple β).mp rfl)
  have win := (M u).first_flux_window h hR.1 sm base pos
  have absorb := critical_absorption (D:=D) h hR.1 sm det base pos
  refine ⟨T,eq,fix,base,pos,win.1,win.2,absorb,fun _ z => critical_transfer h hR.1 step z,?_⟩
  intro alt osc
  have init : (M u).criticalNegative a β ≤ J*E := by
    rcases alt with z|z
    · have bound : (M u).criticalNegative a β ≤ (M u).criticalFlux R β + (B+L)*E := win.2
      have en : 0 ≤ E := sq_nonneg _
      have le : D + (B+L) ≤ J := by unfold J; linarith only [bp,hl,hd]
      linarith only [bound,z,mul_le_mul_of_nonneg_right le en]
    · exact absorb z
  have stay := critical_orbit h hR.1 step (fun α z => (bd α z).2.2) init enough (small R ⟨hR.1,rw'⟩) osc
  exact ⟨stay,(tail (fun k => (stay k).2)).2⟩

end Ricci5.Kummer.Forms.IndependentMarking
