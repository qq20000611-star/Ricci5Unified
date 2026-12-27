import Ricci5.KummerOrbitPrescribedBolt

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


/-- A fixed neighbourhood of the zero section is controlled unconditionally.
Only the part separated from it in normalized fibre coordinates remains. -/
theorem prescribed_away_solution {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Z : ℝ) {τ : ℝ}, τ ∈ Ioc (0:ℝ) (1/64) →
    ∃ (H G : ℕ → ℝ) (D J θ V : ℝ), 0 ≤ V ∧ 0 < J ∧ 0 < θ ∧ (∀ m, 0 < H m) ∧ (∀ m, 0 < G m) ∧ 0 < D ∧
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
        (M u).CapSources A a V ∧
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
            (∀ n : ℕ, (∀ j ≤ n, (M u).WeightedEnergyBall a K (T^[j] originTriple)) →
              (M u).CapControl a (T^[n+1] originTriple)
                ((2*(B+shiftBudget (shiftFactor c C) (coreFactor c) B L)+1)*E)) ∧
            ((M u).AwayFrameBound a Z τ η →
              (∀ n : ℕ, (M u).WeightedEnergyBall a K (T^[n] originTriple) ∧
                (M u).NegativeBudget a K (T^[n+1] originTriple)) ∧
              (∀ n m : ℕ, (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) ≤
                q^n * (4*(L*R^60))) ∧
              ∃ X, (M u).EnergySolution A a K q (4*(L*R^60))
                (fun n => T^[n] originTriple) X) := by
  obtain ⟨f,F,ε,hf,ep,strip⟩ := prescribed_bolt_strip hc hC
  obtain ⟨W,_,reduce⟩ := cap_frame_from_away hf F
  refine ⟨boltWidth f,boltWidth_pos hf,?_⟩
  intro Z τ tau
  obtain ⟨H,G,D,J,θ,V,vp,jp,tp,hp,gp,dp,S,δ₀,hδ,get⟩ :=
    prescribed_frame_solution hc hC (max W Z) tau
  refine ⟨H,G,D,J,θ,V,vp,jp,tp,hp,gp,dp,S,δ₀,hδ,?_⟩
  intro δ small
  obtain ⟨cov,K₀,d,B,L,hk,hd,hb,hl,fam⟩ := get δ small
  refine ⟨cov,K₀,min d (c/4),B,L,hk,lt_min hd (by positivity),hb,hl,?_⟩
  intro K large
  obtain ⟨r,rp,all⟩ := fam K large
  refine ⟨min r (min ε 1),lt_min rp (lt_min ep zero_lt_one),?_⟩
  intro R hR p band
  obtain ⟨rr,rc⟩ := lt_min_iff.mp hR.2
  have he := (pow_le_of_le_one hR.1.le (lt_min_iff.mp rc).2.le
    (by decide : (8:ℕ) ≠ 0)).trans_lt (lt_min_iff.mp rc).1
  obtain ⟨s,M,P,atlas,info⟩ := all R ⟨hR.1,rr⟩ p band
  refine ⟨s,M,P,atlas,?_⟩
  intro u hu
  have hu₁ : u ∈ ball (0:Labels) (d/2) :=
    ball_subset_ball (by linarith [min_le_left d (c/4)]) hu
  have hu₂ : u ∈ ball (0:Labels) (c/8) :=
    ball_subset_ball (by linarith [min_le_right d (c/4)]) hu
  obtain ⟨h,hn,periods,reg,det,q,source,solve⟩ := info u hu₁
  have bounds := strip R hR.1 he p band u hu₂ (M u) s h
  refine ⟨h,hn,periods,reg,det,q,source,?_⟩
  intro g
  obtain ⟨T,eq,fix,base,pos,init,flux,first,weight,ext,far,outside,ctrl,limit⟩ := solve g
  exact ⟨T,eq,fix,base,pos,init,flux,first,weight,ext,far,outside,ctrl,
    fun frame => limit (reduce (M u) (pow_pos hR.1 _) tau bounds frame)⟩

end Ricci5.Kummer.Forms.IndependentMarking
