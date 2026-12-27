import Ricci5.KummerOrbitPeak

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

open RealGeometry.GaugeWeight (radiusAt radius_lower)


variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
  {R K J : ℝ} {T : SmoothPotentialTriple → SmoothPotentialTriple}

theorem peak_orbit {S : Finset Resolved} {δ : ℝ}
    (hd : 0 < δ) (h : M.Realizes p s) (hr : 0 < R)
    (step : ∀ α β, M.WeightedEnergyBall (R^8) K α → M.WeightedEnergyBall (R^8) K β →
      M.energyGap (T β) (T α) ≤ 4*(K*gain (R^8))^2 * M.energyGap β α)
    (prop : ∀ α, M.WeightedEnergyBall (R^8) K α → M.NegativeBudget (R^8) K (T α) →
      M.WeightedEnergyBall (R^8) K (T α))
    (bd : M.criticalNegative (R^8) (T originTriple) ≤ J*(errorSize (R^8))^2)
    (large : 2*J+1 < boxMass δ*K^2/4) (small : 8*K^4*R^(13/2:ℝ) ≤ 1)
    (osc : M.PeakOrbit T (R^8) K δ S) :
    ∀ n : ℕ, M.WeightedEnergyBall (R^8) K (T^[n] originTriple) ∧
      M.NegativeBudget (R^8) K (T^[n+1] originTriple) := by
  have ap := pow_pos hr 8
  have ep : 0 < errorSize (R^8) := Real.rpow_pos_of_pos ap _
  have neg (n : ℕ) (prev : ∀ k ≤ n, M.WeightedEnergyBall (R^8) K (T^[k] originTriple)) :
      M.NegativeBudget (R^8) K (T^[n+1] originTriple) := by
    apply (osc n prev).budget h ap hd
    rw [iterate_succ_apply']
    linarith only [critical_transfer h hr step (prev n le_rfl),bd,
      mul_lt_mul_of_pos_right large (pow_pos ep 2),mul_le_mul_of_nonneg_right small (sq_nonneg (errorSize (R^8)))]
  have stay (n : ℕ) : ∀ k ≤ n, M.WeightedEnergyBall (R^8) K (T^[k] originTriple) := by
    induction n with
    | zero =>
      intro k hk
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact M.origin_ball h _ _
    | succ n ih =>
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl|lt
      · have z := neg n ih
        rw [iterate_succ_apply'] at z ⊢
        exact prop _ (ih n le_rfl) z
      · exact ih k (by omega)
  exact fun n => ⟨stay n n le_rfl,neg n (stay n)⟩

open Metric
theorem prescribed_peak_solution {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
            ((M u).PeakOrbit T a K δ S →
              (∀ n : ℕ, (M u).WeightedEnergyBall a K (T^[n] originTriple) ∧
                (M u).NegativeBudget a K (T^[n+1] originTriple)) ∧
              (∀ n m : ℕ, (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) ≤
                q^n * (4*(L*R^60))) ∧
              ∃ X, (M u).EnergySolution A a K q (4*(L*R^60))
                (fun n => T^[n] originTriple) X) := by
  obtain ⟨S,δ₀,hδ,box⟩ := physical_cover
  refine ⟨S,δ₀,hδ,?_⟩
  intro δ smallδ
  have cov : CoversBoxes S δ := by
    intro y
    obtain ⟨x,hx,hy,bx⟩ := box y
    exact ⟨x,hx,hy,fun a ha => bx a ha δ smallδ⟩
  refine ⟨cov,?_⟩
  have hv : 0 < boxMass δ := mul_pos (half_pos unitMass_pos) (pow_pos smallδ.1 4)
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
  refine ⟨min 1 (min r (min z (min t w))),lt_min one_pos (lt_min rp (lt_min zp (lt_min tp wp))),?_⟩
  intro R hR p band
  obtain ⟨_,rsmall⟩ := lt_min_iff.mp hR.2
  obtain ⟨rl,rt⟩ := lt_min_iff.mp rsmall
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
  have ang := (M u).actual_angular h β
  have init : (M u).criticalNegative a β ≤ J*E :=
    (round_absorption h hR.1 (coreFactor_pos hc) hd region base pos ang).2
  refine ⟨init,win.1.trans init,?_⟩
  intro osc
  have stay := peak_orbit smallδ.1 h hR.1 step (fun α z => (bd α z).2.2) init enough (small R ⟨hR.1,rw'⟩) osc
  have rate := (tail (fun k => (stay k).2)).2.1
  refine ⟨stay,rate,?_⟩
  have dd : (M u).densityClose := fun y => (det y).trans (by norm_num)
  apply (M u).energy_solution h dd hn (g:=g) (pow_pos hR.1 8)
    (by positivity) sq (by positivity) _ _ (fun n => (stay n).1) rate
  intro n
  apply (eq _ _).mp
  rw [iterate_succ_apply']

end Ricci5.Kummer.Forms.IndependentMarking
