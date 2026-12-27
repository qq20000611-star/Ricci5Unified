import Ricci5.KummerOrbitCapOnly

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

/-- The first possible violation is confined to the inner cap charts.
No derivative or mean-value hypothesis is imposed on the flat exterior. -/
theorem prescribed_cap_reduction {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ (H G : ℕ → ℝ) (D J θ : ℝ), 0 < J ∧ 0 < θ ∧ (∀ m, 0 < H m) ∧ (∀ m, 0 < G m) ∧ 0 < D ∧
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
            (∀ y, y ∉ capZone → (M u).OuterWindow R θ y) ∧
            (∀ n : ℕ, (∀ j ≤ n, (M u).WeightedEnergyBall a K (T^[j] originTriple)) →
              (M u).WindowBounds (T^[n+1] originTriple) (J*(4*L)*R^60) ∧
              ∀ y, (M u).OuterWindow R θ y →
                (M u).peakValue a (T^[n+1] originTriple) y ≤ (K*errorSize a)^2/2) ∧
            ((M u).CapPeakOrbit T R K θ δ S →
              (∀ n : ℕ, (M u).WeightedEnergyBall a K (T^[n] originTriple) ∧
                (M u).NegativeBudget a K (T^[n+1] originTriple)) ∧
              (∀ n m : ℕ, (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) ≤
                q^n * (4*(L*R^60))) ∧
              ∃ X, (M u).EnergySolution A a K q (4*(L*R^60))
                (fun n => T^[n] originTriple) X) := by
  obtain ⟨H,G,D,hp,gp,dp,S,δ₀,hδ,get⟩ := prescribed_exterior_solution hc hC
  obtain ⟨J,jp,est⟩ := window_orbit_estimate
  obtain ⟨θ,z,tp,zp,cover⟩ := fixed_outer_windows
  obtain ⟨F,fp,neg⟩ := window_exclusion
  refine ⟨H,G,D,J,θ,jp,tp,hp,gp,dp,S,δ₀,hδ,?_⟩
  intro δ small
  obtain ⟨cov,K₀,d,B,L,hk,hd,hb,hl,fam⟩ := get δ small
  let W := F*(J*(4*L)/θ^4)
  have wp : 0 ≤ W := by unfold W;positivity
  refine ⟨cov,max K₀ (Real.sqrt (2*W)),d,B,L,hk.trans_le (le_max_left _ _),hd,hb,hl,?_⟩
  intro K large
  have big : W ≤ K^2/2 := by
    have le := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans large) 2
    rw [Real.sq_sqrt (by positivity)] at le
    linarith
  obtain ⟨r,rp,all⟩ := fam K ((le_max_left _ _).trans large)
  obtain ⟨t,tp',localEst⟩ := est K
  refine ⟨min r (min t z),lt_min rp (lt_min tp' zp),?_⟩
  intro R hR p band
  obtain ⟨rr,rt⟩ := lt_min_iff.mp hR.2
  obtain ⟨re,rz⟩ := lt_min_iff.mp rt
  obtain ⟨s,M,P,atlas,info⟩ := all R ⟨hR.1,rr⟩ p band
  refine ⟨s,M,P,atlas,?_⟩
  intro u hu
  obtain ⟨h,hn,periods,reg,det,q,solve⟩ := info u hu
  have dd : (M u).densityClose := fun y => (det y).trans (by norm_num)
  refine ⟨h,hn,periods,reg,det,q,?_⟩
  intro g
  obtain ⟨T,eq,fix,base,pos,init,flux,first,weight,ext,limit⟩ := solve g
  have far := cover R ⟨hR.1,rz⟩ (M u)
  have reg' (n : ℕ) (prev : ∀ j ≤ n, (M u).WeightedEnergyBall (R^8) K (T^[j] originTriple)) :
      (M u).WindowBounds (T^[n+1] originTriple) (J*(4*L)*R^60) := by
    rw [mul_assoc J,mul_assoc (4:ℝ)]
    exact localEst R ⟨hR.1,re⟩ (M u) h dd hn (g:=g) (T:=T) (fun _ => (eq _ _).mp rfl)
      (q.le.trans (by norm_num)) L hl base n prev
  have outside (n : ℕ) (prev : ∀ j ≤ n, (M u).WeightedEnergyBall (R^8) K (T^[j] originTriple))
      (y : Resolved) (hy : (M u).OuterWindow R θ y) :
      (M u).peakValue (R^8) (T^[n+1] originTriple) y ≤ (K*errorSize (R^8))^2/2 := by
    refine (neg (M u) h dd hR.1 tp (by positivity : 0 ≤ J*(4*L)) (reg' n prev) y hy).trans ?_
    change W * _ ≤ _
    rw [mul_pow,←div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right big (sq_nonneg _)
  exact ⟨T,eq,fix,base,pos,init,flux,first,weight,ext,far,
    fun n prev => ⟨reg' n prev,outside n prev⟩,fun cap => limit ((cap.remaining far).full outside)⟩

end Ricci5.Kummer.Forms.IndependentMarking
