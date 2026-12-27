import Ricci5.KummerEnergyOrbit

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Conditional energy contraction on the prescribed period family. -/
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

theorem prescribed_energy_contraction {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r d L : ℝ, 0 < r ∧ 0 < d ∧ 0 ≤ L ∧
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
        4*(K*gain a)^2 < 1/4 ∧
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
            (∀ n m : ℕ, (∀ k < n+m, (M u).WeightedEnergyBall a K (T^[k] originTriple)) →
              (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) ≤
                (4*(K*gain a)^2)^n * (4*(L * R^60))) ∧
            ((∀ k : ℕ, (M u).WeightedEnergyBall a K (T^[k] originTriple)) →
              ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
                (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) < ε) ∧
            ∀ α β (n : ℕ), (∀ k < n, (M u).WeightedEnergyBall a K (T^[k] α) ∧
                (M u).WeightedEnergyBall a K (T^[k] β)) →
              (M u).energyGap (T^[n] β) (T^[n] α) ≤ (4*(K*gain a)^2)^n * (M u).energyGap β α := by
  obtain ⟨ε,d,_,ep,dp,_,family⟩ := prescribed_integrated_gram hc hC
  have hn : (closedBall (0:Period) (C+d)).Nonempty :=
    ⟨0,mem_closedBall_self (by positivity)⟩
  obtain ⟨q,_,top⟩ := (isCompact_closedBall _ _).exists_isMaxOn hn PoleFrame.mag_cont.continuousOn
  obtain ⟨ρ,ρp,get⟩ := uniform_adjoint_family (magnitude q)
  obtain ⟨L,Lp,first⟩ := uniform_first_energy (magnitude q)
  obtain ⟨η,ηp,det⟩ := uniform_densityClose (magnitude q)
  obtain ⟨τ,τp,loss⟩ := gain_small K 1 (b:=1/4) (by norm_num)
  have small : ∀ᶠ R : ℝ in 𝓝 0, R^8 < ε :=
    (continuous_id.pow 8).continuousAt.eventually_lt continuousAt_const (by simpa using ep)
  obtain ⟨δ,δp,inc⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨min (min (min ρ δ) (min η τ)) 1,d,L,
    lt_min (lt_min (lt_min ρp δp) (lt_min ηp τp)) one_pos,dp,Lp,?_⟩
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
  have lt : K*gain a < 1/4 := (loss R ⟨hR.1,rt⟩).1
  have nn : 0 ≤ K*gain a := mul_nonneg hK (Real.rpow_pos_of_pos ap _).le
  have bound : 4*(K*gain a)^2 < 1/4 := by
    nlinarith only [mul_pos (sub_pos.mpr lt) (show 0 < 1/4 + K*gain a by linarith)]
  refine ⟨h,norm,periods,bound,?_⟩
  intro g
  obtain ⟨T,solves,fix,shrink,unique,iter⟩ :=
    (N v).weighted_balance_map h size g gap norm close ap (bound.trans (by norm_num))
  have base := first R ⟨hR.1,ro.le⟩ p v s (N v) h band close A norm g (T originTriple)
    ((solves _ _).mp rfl)
  have qp : 0 ≤ 4*(K*gain a)^2 := by positivity
  refine ⟨T,solves,fix,shrink,unique,base,?_,
    (N v).energy_orbit_cauchy h close shrink qp bound.le originTriple,iter⟩
  intro n m stay
  apply ((N v).energy_orbit_tail h close shrink qp bound.le originTriple n m stay).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left base (by norm_num)) (pow_nonneg qp _)


end Ricci5.Kummer.Forms.IndependentMarking
