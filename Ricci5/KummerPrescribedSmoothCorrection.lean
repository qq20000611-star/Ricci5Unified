import Ricci5.KummerSmoothBalanceStep

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The smooth augmented inverse and the correction iteration on the same
family realizing all 48 prescribed periods. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Metric Matrix
open private component_bound from Ricci5.KummerFramingEstimates

theorem prescribed_smooth_correction {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
        (∀ α : SmoothPotentialTriple,
          (∀ i, (M u).RegularTest ((M u).correctedTest A α.val i) ∧
            ∀ {y : Resolved} (F : SurfaceFrame y),
              extDeriv ((M u).correctedTest A α.val i F.index) F.parameter.val = 0) ∧
          (∀ b side i, Integrable ((M u).correctedDensity A α.val i b side) ∧
            (∫ z, (M u).correctedDensity A α.val i b side z) = relativePeriod a p u b i)) ∧
        ∀ g : GaugeMetric,
          (∀ f : Resolved → ℝ, ScalarSmoothOnK3 f → ∀ F : Resolved → Period, SmoothRows F →
            ∃ b : RealCovector, (M u).SmoothAugmented g f F
              (b,(M u).scalarCoeff f,harmonicCoeff (relativePeriod a p v) F) ∧
              ∀ t, (M u).SmoothAugmented g f F t →
                t = (b,(M u).scalarCoeff f,harmonicCoeff (relativePeriod a p v) F)) ∧
          (∀ F : Resolved → Period, SmoothRows F →
            ((∃! b : RealCovector, SmoothCovector b ∧ (M u).weightedCodifferential g b = 0 ∧
              (M u).pairedDerivative b = F) ↔ moment F = 0)) ∧
          ∃ T : SmoothPotentialTriple → SmoothPotentialTriple,
            (∀ α β, T α = β ↔ (M u).SolvesBalanceStep g A α β) ∧
            (∀ α, T α = α ↔
              (∀ i, (M u).weightedCodifferential g (α.val i) = 0) ∧
              ∀ y, (M u).correctedGram A α.val y = 1 ∧
                ((M u).linearRows A α.val y)ᵀ = (M u).linearRows A α.val y) ∧
            (∀ α, T α = α → ∀ {y : Resolved} (F : SurfaceFrame y), y ∈ F.index.active (M u).atlas.S →
              ∀ b : Period, b ≠ 0 →
                0 < formPf (tripleMap (fun i => (M u).correctedTest A α.val i F.index F.parameter.val) b)) ∧
            ∀ α (n : ℕ), (M u).SolvesBalanceStep g A (T^[n] α) (T^[n+1] α) := by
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
  refine ⟨h,norm,periods,?_,?_⟩
  · intro α
    refine ⟨fun i => ⟨(N v).corrected_regular A α.property i,
      fun F => (N v).corrected_closed A α.property i F⟩,?_⟩
    intro b side i
    obtain ⟨ig,e⟩ := (N v).corrected_period A α.property i b side
    exact ⟨ig,e.trans (periods b side i)⟩
  intro g
  exact ⟨fun _ hf _ hF => (N v).smooth_augmented_solve h size g gap hf hF,
    fun _ hF => (N v).smooth_coulomb_iff h size g gap hF,
    (N v).smooth_balance_map h size g gap norm⟩

end Ricci5.Kummer.Forms.IndependentMarking
