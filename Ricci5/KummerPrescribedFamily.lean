import Ricci5.KummerWeightedPrescribedCap

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Prescribed periods and weighted mixed cap bounds on one family. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric Matrix
open scoped Quaternion Manifold Matrix.Norms.Operator
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart PoleFrame
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
local notation "∞" => (⊤ : ℕ∞)

theorem weighted_prescribed_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (B : ℝ) :
    ∃ (r d : ℝ) (J : ℕ → ℝ) (K : Tip → Fin 3 → Fin 3 → ℕ → ℝ),
      0 < r ∧ 0 < d ∧ (∀ n, 0 < J n) ∧ (∀ b i j n, 0 < K b i j n) ∧
      ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
      ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
        (∀ u, (M u).atlas = P) ∧
        ∀ u ∈ ball (0:Labels) d,
          let a := R^8
          let v := preimageShift a p u
          let A := normalizer a (p+v)
          (M u).Realizes (relativePeriod a p v) s ∧
          (∀ n, ‖iteratedFDeriv ℝ n (preimageShift a p - id) u‖ ≤ J n * a^4) ∧
          (∀ n, ‖iteratedFDeriv ℝ n (fun z => normalizer a (p+preimageShift a p z) - 1) u‖ ≤
            J n * a^4 ∧ ‖iteratedFDeriv ℝ n
              (fun z => normalizer a (p+preimageShift a p z) - 1 - a^4 • leading (p+z)) u‖ ≤ J n * a^8) ∧
          (∀ i w, ContDiff ℝ ∞ (bundled ((M u).field (axis (Aᵀ *ᵥ w)) i)) ∧
            extDeriv (bundled ((M u).field (axis (Aᵀ *ᵥ w)) i)) = 0) ∧
          (∀ i x, ∃ L : C2 ≃L[ℝ] C2, ∀ w : Period, w ≠ 0 →
            0 < pf ((M u).field (axis (Aᵀ *ᵥ w)) i x) (L ∘ oriented)) ∧
          (∀ b side i, (∫ z : ℂ, (M u).axisDensity (A i) b side z) = relativePeriod a p u b i) ∧
          (∀ i j, (∫ y, (M u).axisGram A y i j ∂flatMeasure) = (1 : Mat) i j ∧
            (∫ y, |(M u).axisGram A y i j - (1 : Mat) i j| ∂flatMeasure) ≤ 16 * ‖p+u‖^2 * a^4) ∧
          ∀ b i j, ∀ w ∈ closedBall (0:ℍ) B,
            (∀ side (x : affineDomain), radiusSq x = R^2 * Quaternion.normSq w →
              (M u).axisGram A (chartParam b side x) i j - (1 : Mat) i j = capSource R p b i j (u,w)) ∧
            ContDiffAt ℝ ∞ (capSource R p b i j) (u,w) ∧
            ∀ n, R^(5/4:ℝ) * ‖iteratedFDeriv ℝ n (capSource R p b i j) (u,w)‖ ≤
              K b i j n * a^(117/32:ℝ) := by
  obtain ⟨ε,d,J,ep,dp,jp,family⟩ := prescribed_integrated_gram hc hC
  obtain ⟨δ,_,δp,_,band⟩ := uniform_spin hc hC
  obtain ⟨ρ,ρp,est⟩ := cap_uniform_profile (half_pos hc) (2*C) B
  choose K kp bounds using est
  have small : ∀ᶠ R : ℝ in 𝓝 0, R^8 < ε :=
    (continuous_id.pow 8).continuousAt.eventually_lt continuousAt_const (by simpa using ep)
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨min r ρ,min (d/2) δ,J,K,lt_min rp ρp,lt_min (half_pos dp) δp,jp,kp,?_⟩
  intro R hR p hp
  obtain ⟨rr,rrho⟩ := lt_min_iff.mp hR.2
  have ra : R^8 < ε := inc (mem_ball_zero_iff.mpr (by
    rw [Real.norm_eq_abs,abs_of_pos hR.1]; exact rr))
  obtain ⟨s,N,P,fixed,sol⟩ := family (R^8) ⟨pow_pos hR.1 _,ra⟩ p hp
  refine ⟨s,fun u => N (preimageShift (R^8) p u),P,fun u => fixed _,?_⟩
  intro u hu a v A
  obtain ⟨_,h,reg,back,_,_,dv,_,da,_,l1,_,closed,definite,periods,gram⟩ :=
    sol u (ball_subset_ball (min_le_left _ _) hu)
  refine ⟨h,dv,da,closed,definite,periods,fun i j => ⟨(gram i j).2,l1 i j⟩,?_⟩
  intro b i j w hw
  have hit : (p+u,w) ∈ capRegion (c/2) (2*C) B := by
    refine ⟨?_,hw⟩
    intro k _
    obtain ⟨t,get⟩ := band (p k) (hp k)
    have e : p k + u k ∈ ball (p k) δ := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
      exact (norm_le_pi_norm u k).trans_lt ((mem_ball_zero_iff.mp hu).trans_le (min_le_right _ _))
    have hm := (get _ e).2.1
    exact ⟨hm.1.le,hm.2.le⟩
  have data (n : ℕ) := bounds b i j n R ⟨hR.1.le,rrho.le⟩ _ hit
  have jets (n : ℕ) := cap_source_estimate (p:=p) (u:=u) (w:=w) hR.1 n (data n).1 (data n).2
  exact ⟨fun side x hx => (N v).cap_source_value hR.1 h reg back b side x w hx i j,
    (jets 0).1,fun n => (jets n).2⟩

end Ricci5.Kummer.Forms.IndependentMarking
