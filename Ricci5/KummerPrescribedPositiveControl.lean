import Ricci5.KummerNegativeCriterion

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Uniform control of the positive part and the remaining negative-part criterion. -/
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

open PeriodChart Matrix Metric
open private component_bound from Ricci5.KummerFramingEstimates

theorem prescribed_positive_control_density {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ K₀ d L : ℝ, 0 < K₀ ∧ 0 < d ∧ 0 ≤ L ∧ ∀ K ≥ K₀, ∃ r : ℝ, 0 < r ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) (d/2),
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        (M u).Realizes (relativePeriod a p v) s ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        (∀ b side i, (∫ z : ℂ, (M u).axisDensity (A i) b side z) = relativePeriod a p u b i) ∧
        (M u).densityClose ∧ (M u).AxisBudget A a K ∧ 4*(K*gain a)^2 < 1/16 ∧
        ∀ g : GaugeMetric,
          ∃ T : SmoothPotentialTriple → SmoothPotentialTriple,
            (∀ α β, T α = β ↔ (M u).SolvesBalanceStep g A α β) ∧
            (∀ α, T α = α ↔ (∀ i, (M u).weightedCodifferential g (α.val i) = 0) ∧
              ∀ y, (M u).correctedGram A α.val y = 1 ∧ ((M u).linearRows A α.val y)ᵀ = (M u).linearRows A α.val y) ∧
            (∀ α β, (M u).WeightedEnergyBall a K α → (M u).WeightedEnergyBall a K β →
              (M u).energyGap (T β) (T α) ≤ 4*(K*gain a)^2 * (M u).energyGap β α) ∧
            (∀ α β, (M u).WeightedEnergyBall a K α → (M u).WeightedEnergyBall a K β →
              T α = α → T β = β → α = β) ∧
            (M u).energyGap (T originTriple) originTriple ≤ L * R^60 ∧
            (∀ α, (M u).WeightedEnergyBall a K α →
              (M u).energyGap (T α) originTriple ≤ (8*K^4 + 2*L)*R^60 ∧
              (∀ y, (physicalWeight a y)^2 * (M u).positiveTotal (T α) y ≤ 9/32*(K*errorSize a)^2) ∧
              ((M u).NegativeBudget a K (T α) → (M u).WeightedEnergyBall a K (T α))) ∧
            ((∀ k : ℕ, (M u).NegativeBudget a K (T^[k+1] originTriple)) →
              (∀ k : ℕ, (M u).WeightedEnergyBall a K (T^[k] originTriple)) ∧
              (∀ n m : ℕ, (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) ≤
                (4*(K*gain a)^2)^n * (4*(L * R^60))) ∧
              ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
                (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) < ε) := by
  obtain ⟨ε,d,_,ep,dp,_,family⟩ := prescribed_integrated_gram hc hC
  have hn : (closedBall (0:Period) (C+d)).Nonempty :=
    ⟨0,mem_closedBall_self (by positivity)⟩
  obtain ⟨q,_,top⟩ := (isCompact_closedBall _ _).exists_isMaxOn hn PoleFrame.mag_cont.continuousOn
  obtain ⟨ρ,ρp,get⟩ := uniform_adjoint_family (magnitude q)
  obtain ⟨L,Lp,first⟩ := uniform_first_energy (magnitude q)
  obtain ⟨η,ηp,det⟩ := uniform_densityClose (magnitude q)
  obtain ⟨B,Bp,axisBd⟩ := uniform_weighted_axis (magnitude q)
  refine ⟨8*B,d,L,by positivity,dp,Lp,?_⟩
  intro K large
  have hK : 0 ≤ K := (by positivity : 0 ≤ 8*B).trans large
  obtain ⟨τ,τp,loss⟩ := gain_small K 1 (b:=1/8) (by norm_num)
  have small : ∀ᶠ R : ℝ in 𝓝 0, R^8 < ε :=
    (continuous_id.pow 8).continuousAt.eventually_lt continuousAt_const (by simpa using ep)
  obtain ⟨δ,δp,inc⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨min (min (min ρ δ) (min η τ)) 1,
    lt_min (lt_min (lt_min ρp δp) (lt_min ηp τp)) one_pos,?_⟩
  intro R hR p hp
  obtain ⟨r₀,ro⟩ := lt_min_iff.mp hR.2
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp r₀
  obtain ⟨rl,rs⟩ := lt_min_iff.mp r₁
  obtain ⟨rd,rt⟩ := lt_min_iff.mp r₂
  have re : R^8 < ε := inc (mem_ball_zero_iff.mpr (by
    rw [Real.norm_eq_abs,abs_of_pos hR.1]; exact rs))
  obtain ⟨s,N,P,fixed,sol⟩ := family (R^8) ⟨pow_pos hR.1 _,re⟩ p hp
  refine ⟨s,fun u => N (preimageShift (R^8) p u),P,fun _ => fixed _,?_⟩
  intro u hu a v A
  obtain ⟨hv,h,_,_,_,_,_,_,_,_,_,norm,_,_,periods,_⟩ := sol u hu
  have band (b : Tip) : magnitude (p b + v b) ≤ magnitude q := by
    have pb : ‖p b‖ ≤ C := by
      apply (pi_norm_le_iff_of_nonneg hC.le).mpr
      intro i
      rw [Real.norm_eq_abs]
      exact (component_bound _ _).trans (hp b).2
    have vb : ‖v b‖ ≤ d := (norm_le_pi_norm v b).trans (mem_ball_zero_iff.mp hv).le
    exact top (mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (add_le_add pb vb)))
  obtain ⟨size,gap⟩ := get R ⟨hR.1,rl⟩ p v s (N v) h band
  have close := det R ⟨hR.1,rd⟩ p v s (N v) h band
  have ap : 0 < a := pow_pos hR.1 _
  have ax : (N v).AxisBudget A a K := by
    intro y i j
    apply (axisBd R ⟨hR.1,ro.le⟩ p v s (N v) h band close A norm y i j).trans
    have ep' : 0 < errorSize a := Real.rpow_pos_of_pos ap _
    change B * errorSize a ≤ K * errorSize a / 8
    linarith only [mul_le_mul_of_nonneg_right large ep'.le]
  have lt : K*gain a < 1/8 := (loss R ⟨hR.1,rt⟩).1
  have nn : 0 ≤ K*gain a := mul_nonneg hK (Real.rpow_pos_of_pos ap _).le
  have bound : 4*(K*gain a)^2 < 1/16 := by
    nlinarith only [mul_pos (sub_pos.mpr lt) (show 0 < 1/8 + K*gain a by linarith)]
  refine ⟨h,norm,periods,close,ax,bound,?_⟩
  intro g
  obtain ⟨T,solves,fix,shrink,unique,_⟩ :=
    (N v).weighted_balance_map h size g gap norm close ap (bound.trans (by norm_num))
  have base := first R ⟨hR.1,ro.le⟩ p v s (N v) h band close A norm g (T originTriple)
    ((solves _ _).mp rfl)
  have qp : 0 ≤ 4*(K*gain a)^2 := by positivity
  have bs : 4*(K*gain a)^2 ≤ 1/4 := bound.le.trans (by norm_num)
  have step (α) := (solves α (T α)).mp rfl
  have prop (α) := (step α).ball_of_negative h norm close ap hK lt.le ax
  refine ⟨T,solves,fix,shrink,unique,base,?_,?_⟩
  · intro α wa
    exact ⟨(N v).output_energy_at_scale h ⟨hR.1,ro.le⟩ shrink base wa,
      (step α).weighted_positive h norm close ap hK lt.le ax wa,prop α wa⟩
  · intro neg
    have stay := (N v).orbit_ball_of_negative h prop neg
    refine ⟨stay,?_,(N v).energy_orbit_cauchy h close shrink qp bs originTriple stay⟩
    intro n m
    apply ((N v).energy_orbit_tail h close shrink qp bs originTriple n m (fun k _ => stay k)).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left base (by norm_num)) (pow_nonneg qp _)


theorem prescribed_positive_control {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ K₀ d L : ℝ, 0 < K₀ ∧ 0 < d ∧ 0 ≤ L ∧ ∀ K ≥ K₀, ∃ r : ℝ, 0 < r ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) (d/2),
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        (M u).Realizes (relativePeriod a p v) s ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        (∀ b side i, (∫ z : ℂ, (M u).axisDensity (A i) b side z) = relativePeriod a p u b i) ∧
        (M u).AxisBudget A a K ∧ 4*(K*gain a)^2 < 1/16 ∧
        ∀ g : GaugeMetric,
          ∃ T : SmoothPotentialTriple → SmoothPotentialTriple,
            (∀ α β, T α = β ↔ (M u).SolvesBalanceStep g A α β) ∧
            (∀ α, T α = α ↔ (∀ i, (M u).weightedCodifferential g (α.val i) = 0) ∧
              ∀ y, (M u).correctedGram A α.val y = 1 ∧ ((M u).linearRows A α.val y)ᵀ = (M u).linearRows A α.val y) ∧
            (∀ α β, (M u).WeightedEnergyBall a K α → (M u).WeightedEnergyBall a K β →
              (M u).energyGap (T β) (T α) ≤ 4*(K*gain a)^2 * (M u).energyGap β α) ∧
            (∀ α β, (M u).WeightedEnergyBall a K α → (M u).WeightedEnergyBall a K β →
              T α = α → T β = β → α = β) ∧
            (M u).energyGap (T originTriple) originTriple ≤ L * R^60 ∧
            (∀ α, (M u).WeightedEnergyBall a K α →
              (M u).energyGap (T α) originTriple ≤ (8*K^4 + 2*L)*R^60 ∧
              (∀ y, (physicalWeight a y)^2 * (M u).positiveTotal (T α) y ≤ 9/32*(K*errorSize a)^2) ∧
              ((M u).NegativeBudget a K (T α) → (M u).WeightedEnergyBall a K (T α))) ∧
            ((∀ k : ℕ, (M u).NegativeBudget a K (T^[k+1] originTriple)) →
              (∀ k : ℕ, (M u).WeightedEnergyBall a K (T^[k] originTriple)) ∧
              (∀ n m : ℕ, (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) ≤
                (4*(K*gain a)^2)^n * (4*(L * R^60))) ∧
              ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
                (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) < ε) := by
  obtain ⟨K₀,d,L,hk,hd,hl,get⟩ := prescribed_positive_control_density hc hC
  refine ⟨K₀,d,L,hk,hd,hl,?_⟩
  intro K hK
  obtain ⟨r,hr,all⟩ := get K hK
  refine ⟨r,hr,?_⟩
  intro R hR p hp
  obtain ⟨s,M,P,fixed,family⟩ := all R hR p hp
  refine ⟨s,M,P,fixed,?_⟩
  intro u hu
  obtain ⟨h,norm,periods,_,rest⟩ := family u hu
  exact ⟨h,norm,periods,rest⟩

end Ricci5.Kummer.Forms.IndependentMarking
