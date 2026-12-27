import Ricci5.KummerPatchIteration

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The estimates hold on the same prescribed-period family and the same correction map. -/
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

theorem prescribed_patch_control {c C ν : ℝ} (hc : 0 < c) (hC : 0 < C) (hv : 0 < ν) :
    ∃ K₀ d L : ℝ, 0 < K₀ ∧ 0 < d ∧ 0 ≤ L ∧ ∀ K ≥ K₀, ∃ r : ℝ, 0 < r ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) (d/2),
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        let q := 4*(K*gain a)^2
        (M u).Realizes (relativePeriod a p v) s ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        (∀ b side i, (∫ z : ℂ, (M u).axisDensity (A i) b side z) = relativePeriod a p u b i) ∧
        (M u).densityClose ∧ (M u).AxisBudget A a K ∧ q < 1/16 ∧
        ∀ g : GaugeMetric,
          ∃ T : SmoothPotentialTriple → SmoothPotentialTriple,
            (∀ α β, T α = β ↔ (M u).SolvesBalanceStep g A α β) ∧
            (∀ α, T α = α ↔ (∀ i, (M u).weightedCodifferential g (α.val i) = 0) ∧
              ∀ y, (M u).correctedGram A α.val y = 1 ∧ ((M u).linearRows A α.val y)ᵀ = (M u).linearRows A α.val y) ∧
            (M u).energyGap (T originTriple) originTriple ≤ L*R^60 ∧
            (∀ y, (physicalWeight a y)^2 * (M u).positiveTotal (T originTriple) y ≤
              9/128*(K*errorSize a)^2) ∧
            (∀ y, R ≤ radiusAt a y →
              (physicalWeight a y)^2 * (M u).energyGap (T originTriple) originTriple ≤
                L * (radiusAt a y)^4 * (errorSize a)^2) ∧
            (∀ α, (M u).WeightedEnergyBall a K α →
              (M u).ScaleGap a (4*K^4*R^(13/2:ℝ)) (T α) (T originTriple)) ∧
            (∀ n m : ℕ, (∀ k < n+1+m, (M u).WeightedEnergyBall a K (T^[k] originTriple)) →
              (M u).ScaleGap a (q^n * (16*K^2*L*R^28)) (T^[n+1+m] originTriple) (T^[n+1] originTriple)) ∧
            ((M u).FirstPatchTest R K L (T originTriple) → (M u).OrbitOscillation T R K ν →
              (∀ n : ℕ, (M u).WeightedEnergyBall a K (T^[n] originTriple) ∧
                (M u).NegativeBudget a K (T^[n+1] originTriple)) ∧
              (∀ n m : ℕ, (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) ≤
                q^n * (4*(L*R^60))) ∧
              ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
                (M u).energyGap (T^[n+m] originTriple) (T^[n] originTriple) < ε) := by
  obtain ⟨K₀,d,L,hk,hd,hl,get⟩ := prescribed_positive_control_density hc hC
  refine ⟨K₀,d,L,hk,hd,hl,?_⟩
  intro K large
  have kp := hk.trans_le large
  obtain ⟨r,rp,family⟩ := get K large
  have ct : Continuous (fun R : ℝ => 16*K^2*L*R^28) :=
    continuous_const.mul (continuous_id.pow 28)
  have ev : ∀ᶠ R in 𝓝 (0:ℝ), 16*K^2*L*R^28 < ν*(K^2/64) :=
    ct.continuousAt.eventually_lt continuousAt_const (by norm_num; positivity)
  obtain ⟨t,tp,inc⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨min r t,lt_min rp tp,?_⟩
  intro R hR p hp
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hR.2
  have enough : 16*K^2*L*R^28 < ν*(K^2/64) :=
    inc (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos hR.1]; exact rt))
  obtain ⟨s,M,P,fixed,all⟩ := family R ⟨hR.1,rl⟩ p hp
  refine ⟨s,M,P,fixed,?_⟩
  intro u hu a v A q
  obtain ⟨h,hn,periods,det,ax,small,solve⟩ := all u hu
  refine ⟨h,hn,periods,det,ax,small,?_⟩
  intro g
  obtain ⟨T,eq,fix,step,_,base,bd,tail⟩ := solve g
  have le : q ≤ 1/4 := small.le.trans (by norm_num)
  have pos := (M u).first_positive_sharp h det hn ((eq originTriple _).mp rfl) (pow_pos hR.1 8) ax
  refine ⟨T,eq,fix,base,pos,(M u).outer_scale_energy hR.1 hl base,
    fun _ w => (M u).nonlinear_scale_gap h hR.1 step w,
    (M u).orbit_scale_gap h det hR.1 hl step le base,?_⟩
  intro test osc
  have stay := first_exit_excluded h det hR.1 hl step le base pos
    (fun α w => (bd α w).2.2) enough test osc
  exact ⟨stay,(tail (fun k => (stay k).2)).2⟩

end Ricci5.Kummer.Forms.IndependentMarking
