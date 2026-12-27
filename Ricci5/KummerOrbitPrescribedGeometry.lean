import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitCapExclusion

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


/-- A sufficient condition involving only the marked background, with no
hypotheses on the peaks or derivatives of the nonlinear iterates. -/
theorem prescribed_geometry_solution {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    {𝓛 : Set RowJetData} (compact : IsCompact 𝓛) (ell : ∀ z ∈ 𝓛, negativeKernel z.1)
    {W τ : ℝ} (wp : 0 ≤ W) (tau : τ ∈ Ioc (0:ℝ) (1/64)) :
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
            (∀ n : ℕ, (∀ j ≤ n, (M u).WeightedEnergyBall a K (T^[j] originTriple)) →
              (M u).CapControl a (T^[n+1] originTriple)
                ((2*(B+shiftBudget (shiftFactor c C) (coreFactor c) B L)+1)*E)) ∧
            ((M u).CapGeometry A a 𝓛 W τ →
              (∀ n : ℕ, (M u).WeightedEnergyBall a K (T^[n] originTriple) ∧
                (M u).NegativeBudget a K (T^[n+1] originTriple)) ∧
              (∀ n m : ℕ, (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) ≤
                q^n * (4*(L*R^60))) ∧
              ∃ X, (M u).EnergySolution A a K q (4*(L*R^60))
                (fun n => T^[n] originTriple) X) := by
  obtain ⟨H,G,D,J,θ,jp,tp,hp,gp,dp,S,δ₀,hδ,get⟩ := prescribed_cap_reduction hc hC
  refine ⟨H,G,D,J,θ,jp,tp,hp,gp,dp,S,δ₀,hδ,?_⟩
  intro δ small
  obtain ⟨cov,K₀,d,B,L,hk,hd,hb,hl,fam⟩ := get δ small
  let I := shiftBudget (shiftFactor c C) (coreFactor c) B L
  have ip : 0 ≤ I := shiftBudget_nonneg (le_max_left _ _) (coreFactor_pos hc) hb hl
  let Y := 2*(B+I)+1
  have yp : 0 ≤ Y := by unfold Y;positivity
  obtain ⟨F,fp,exclude⟩ := cap_exclusion compact ell wp yp tau
  obtain ⟨K₁,kp,threshold⟩ := critical_threshold fp one_pos
  refine ⟨cov,max K₀ K₁,d,B,L,hk.trans_le (le_max_left _ _),hd,hb,hl,?_⟩
  intro K large
  obtain ⟨big,t,tp',tiny⟩ := threshold K ((le_max_right _ _).trans large)
  obtain ⟨r,rp,all⟩ := fam K ((le_max_left _ _).trans large)
  obtain ⟨w,wp',bd⟩ := exclude K
  refine ⟨min (min r t) (min w coreRadius),lt_min (lt_min rp tp')
    (lt_min wp' (by core_bound)),?_⟩
  intro R hR p band
  obtain ⟨rt,rw'⟩ := lt_min_iff.mp hR.2
  obtain ⟨rr,rt⟩ := lt_min_iff.mp rt
  obtain ⟨rw',rc⟩ := lt_min_iff.mp rw'
  have hr := hR.1
  have ap := pow_pos hr 8
  have ad := (pow_le_of_le_one hr.le (rc.le.trans core_le_one)
    (by decide : (8:ℕ) ≠ 0)).trans_lt rw'
  obtain ⟨s,M,P,atlas,info⟩ := all R ⟨hr,rr⟩ p band
  refine ⟨s,M,P,atlas,?_⟩
  intro u hu
  obtain ⟨h,hn,periods,reg,det,q,solve⟩ := info u hu
  have dd : (M u).densityClose := fun y => (det y).trans (by norm_num)
  refine ⟨h,hn,periods,reg,det,q,?_⟩
  intro g
  obtain ⟨T,eq,fix,base,pos,init,flux,first,weight,ext,far,outside,limit⟩ := solve g
  have ctrl (n : ℕ) (prev : ∀ j ≤ n, (M u).WeightedEnergyBall (R^8) K (T^[j] originTriple)) :
      (M u).CapControl (R^8) (T^[n+1] originTriple) (Y*(errorSize (R^8))^2) := by
    rw [iterate_succ_apply']
    exact (M u).cap_control_step h dd hn (g:=g) (T:=T) (fun _ => (eq _ _).mp rfl)
      ⟨hr,rc⟩ (tiny R ⟨hr,rt⟩) pos init (prev n le_rfl)
  refine ⟨T,eq,fix,base,pos,init,flux,first,weight,ext,far,outside,ctrl,?_⟩
  intro geo
  apply limit
  intro n prev β b side p' _ y no _ high
  have hy : y ∈ capZone := by by_contra e; exact no (far y e)
  have mass (j : ℕ) (hj : j ≤ n+1) :
      (M u).criticalEnergy (R^8) (T^[j] originTriple) ≤ Y*(errorSize (R^8))^2 := by
    cases j with
    | zero => exact ((M u).critical_origin_le h ap).trans (by positivity)
    | succ j => exact (ctrl j (fun k hk => prev k (by omega))).1
  have lo := bd _ ⟨ap,ad⟩ (M u) h dd hn (g:=g) (T:=T) (fun _ => (eq _ _).mp rfl)
    (n+1) (fun j hj => prev j (by omega)) mass geo y hy
  have ff : F ≤ K^2/2 := by linarith only [big,fp]
  rw [mul_pow,←div_mul_eq_mul_div] at high
  exact (high.not_ge (lo.trans (mul_le_mul_of_nonneg_right ff (sq_nonneg _)))).elim

end Ricci5.Kummer.Forms.IndependentMarking
