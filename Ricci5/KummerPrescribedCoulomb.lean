import Ricci5.KummerWeakAugmentedRange
import Ricci5.KummerAugmentedCokernel
import Ricci5.KummerPrescribedWeakRange

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Weak augmented solvability and Coulomb gauge on the same family as the 48 prescribed periods.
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

theorem prescribed_coulomb_range {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
        ∀ g : GaugeMetric,
          (∀ f : Resolved → ℝ, ScalarSmoothOnK3 f → ∀ F : Resolved → Period, SmoothRows F →
            ∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure) (r : Probe),
              (M u).WeakAugmented g (weakForm P w - scalarDifferential P r.val)
                f F ((M u).scalarCoeff f) (harmonicCoeff (relativePeriod a p v) F)) ∧
          (∀ F : Resolved → Period, SmoothRows F →
            ((∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure),
              (M u).WeakEquation F (weakForm P w) ∧ (M u).WeakCoulomb g (weakForm P w)) ↔
                moment F = 0)) ∧
          ∀ α : Potentials, (∀ i, SmoothCovector (α i)) →
            ∃ (S : Fin 3 → Finset Probe) (w : ∀ i, ↥(S i) → Lp ℝ 2 flatMeasure),
              ∀ i, (M u).WeakEquation ((M u).balancedData A α i) (weakForm P (w i)) ∧
                (M u).WeakCoulomb g (weakForm P (w i)) := by
  obtain ⟨ε,d,_,ep,dp,_,family⟩ := prescribed_integrated_gram hc hC
  have hn : (closedBall (0:Period) (C+d)).Nonempty :=
    ⟨0,mem_closedBall_self (by positivity)⟩
  obtain ⟨q,_,top⟩ := (isCompact_closedBall _ _).exists_isMaxOn hn PoleFrame.mag_cont.continuousOn
  obtain ⟨ρ,ρp,get⟩ := uniform_adjoint_family (magnitude q)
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
  obtain ⟨size,gap⟩ := get R ⟨hR.1,rl⟩ p v s (N v) h band
  refine ⟨h,norm,periods,?_⟩
  intro g
  rw [←fixed v]
  refine ⟨fun _ hf _ hF => (N v).weak_augmented_solve h size g gap hf hF,
    fun _ hF => (N v).coulomb_range_iff h g gap hF,?_⟩
  intro α hα
  have soln (i : Fin 3) : ∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure),
      (N v).WeakEquation ((N v).balancedData A α i) (weakForm (N v).atlas w) ∧
        (N v).WeakCoulomb g (weakForm (N v).atlas w) := by
    obtain ⟨hs,hm,_⟩ := (N v).balanced_projection h norm hα i
    exact (N v).coulomb_solve h g gap (contMDiff_pi_space.mp hs) hm
  choose S w eq using soln
  exact ⟨S,w,eq⟩

end Ricci5.Kummer.Forms.IndependentMarking
