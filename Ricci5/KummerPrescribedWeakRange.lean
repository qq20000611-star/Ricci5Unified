import Ricci5.KummerWeakRowPairing

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The gap and weak solvability on the same family as the 48 prescribed periods.
R and the relative parameter ball are chosen before any tests or sources. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open PeriodChart Metric Matrix
open private component_bound from Ricci5.KummerFramingEstimates

theorem prescribed_weak_range {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧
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
        (∀ f : Resolved → Period, SmoothRows f →
          ((∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure),
            (M u).WeakEquation f (weakForm P w)) ↔ moment f = 0)) ∧
        ∀ α : Potentials, (∀ i, SmoothCovector (α i)) →
          ∃ (S : Fin 3 → Finset Probe) (w : ∀ i, ↥(S i) → Lp ℝ 2 flatMeasure),
            ∀ i, (M u).WeakEquation ((M u).balancedData A α i) (weakForm P (w i)) := by
  obtain ⟨ε,d,_,ep,dp,_,family⟩ := prescribed_integrated_gram hc hC
  have hn : (closedBall (0:Period) (C+d)).Nonempty :=
    ⟨0,mem_closedBall_self (by positivity)⟩
  obtain ⟨q,_,top⟩ := (isCompact_closedBall _ _).exists_isMaxOn hn PoleFrame.mag_cont.continuousOn
  obtain ⟨ρ,ρp,get⟩ := uniform_adjointGap (magnitude q)
  have small : ∀ᶠ R : ℝ in 𝓝 0, R^8 < ε :=
    (continuous_id.pow 8).continuousAt.eventually_lt continuousAt_const (by simpa using ep)
  obtain ⟨δ,δp,inc⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨min ρ δ,d,lt_min ρp δp,dp,?_⟩
  intro R hR p hp
  obtain ⟨rl,rs⟩ := lt_min_iff.mp hR.2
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
  have gap := get R ⟨hR.1,rl⟩ p v s (N v) h band
  refine ⟨h,norm,periods,?_,?_⟩
  · intro f hf
    rw [←fixed v]
    exact (N v).weak_range_iff gap hf
  · intro α hα
    choose S w eq using (N v).weak_balanced_solve h gap norm hα
    refine ⟨S,w,?_⟩
    intro i
    rw [←fixed v]
    exact (eq i).toEquation

end Ricci5.Kummer.Forms.IndependentMarking
