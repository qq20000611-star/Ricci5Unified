import Ricci5.KummerSmoothCokernel

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

open DifferentialGeometry

def AnnihilatesAugmented (M : IndependentMarking) (g : SmoothRiemannianMetric realModel Resolved)
    (r : Resolved → ℝ) (f : RowFunctions) : Prop :=
  ∀ a : RealCovector, SmoothCovector a → ∀ c : ℝ, ∀ v : Period,
    (∫ y, r y * (M.weightedCodifferential g a y + c) * M.volumeFactor y +
      ∑ i, f i y * (M.pairedDerivative a y i + M.basisTerm v y i) ∂flatMeasure) = 0

theorem smooth_augmented_cokernel (M : IndependentMarking)
    {p : Tip → Period} {s : Tip → Bool} (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8)
    (gap : ∀ y, adjointGap (M.wedgeDensity y)) (g : SmoothRiemannianMetric realModel Resolved)
    {r : Resolved → ℝ} {f : RowFunctions} (hr : ScalarSmoothOnK3 r)
    (hf : ∀ i, ScalarSmoothOnK3 (f i)) (ann : M.AnnihilatesAugmented g r f) :
    r = 0 ∧ f = 0 := by
  have hs : SmoothCovector (scalarDifferential M.atlas (fun _ => 0)) :=
    scalarDifferential_smooth _ contMDiff_const
  obtain ⟨u,hu,he,hb⟩ := M.scalar_gauge_fix h hp g hs hr
  have eq := (M.scalarEquation_iff h g hu _ _).mp he
  have z := ann _ hu (M.scalarCoeff r) 0
  rw [hb,(M.paired_kernel_iff hs).mpr (scalarDifferential_closed M.atlas contMDiff_const)] at z
  simp only [eq,basisTerm,Matrix.mulVec_zero,Pi.zero_apply,zero_add,mul_zero,
    Finset.sum_const_zero,add_zero] at z
  have ct : Continuous (fun y => r y * r y * M.volumeFactor y) :=
    (hr.continuous.mul hr.continuous).mul (M.volumeFactor_smooth h).continuous
  have nn (y) : 0 ≤ r y * r y * M.volumeFactor y :=
    mul_nonneg (mul_self_nonneg _) (M.markedVolume_pos h y).le
  have ae := (integral_eq_zero_iff_of_nonneg nn (ct.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).mp z
  have all := Measure.eq_of_ae_eq ae ct continuous_const
  have zr : r = 0 := by
    funext y
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp (congrFun all y)).resolve_right
      (M.markedVolume_pos h y).ne')
  refine ⟨zr,M.smooth_augmented_row_cokernel h hp gap hf ?_⟩
  intro a ha v
  simpa only [zr,Pi.zero_apply,zero_mul,zero_add] using ann a ha 0 v

open private component_bound from Ricci5.KummerFramingEstimates

theorem uniform_adjoint_family (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r, ∀ (p u : Tip → Period) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) →
      ‖relativePeriod (R^8) p u‖ ≤ 1/8 ∧ ∀ y, adjointGap (M.wedgeDensity y) := by
  obtain ⟨r,hr,ok⟩ := uniform_adjointGap C
  obtain ⟨ε,_,ep,_,jets⟩ := uniform_inverse_jets (max C 0)
  have tiny : ∀ᶠ R in 𝓝 (0:ℝ), R^8 < ε :=
    (continuous_id.pow 8).continuousAt.eventually_lt continuousAt_const (by simpa using ep)
  obtain ⟨t,tp,inc⟩ := Metric.mem_nhds_iff.mp tiny
  refine ⟨min r t,lt_min hr tp,?_⟩
  intro R hR p u s M h hm
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hR.2
  have hit : R^8 < ε := inc (mem_ball_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos hR.1]; exact rt))
  have nn : 0 ≤ max C 0 := le_max_right _ _
  have nrm : ‖p+u‖ ≤ max C 0 := (pi_norm_le_iff_of_nonneg nn).mpr fun b =>
    (pi_norm_le_iff_of_nonneg nn).mpr fun i =>
      ((component_bound (p b+u b) i).trans (hm b)).trans (le_max_left _ _)
  exact ⟨(jets _ ⟨(pow_pos hR.1 8).le,hit.le⟩ p u nrm).1.le,ok R ⟨hR.1,rl⟩ p u s M h hm⟩

theorem uniform_augmented_cokernel (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r, ∀ (p u : Tip → Period) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) →
      ∀ (g : SmoothRiemannianMetric realModel Resolved) (b : Resolved → ℝ) (f : RowFunctions),
        ScalarSmoothOnK3 b → (∀ i, ScalarSmoothOnK3 (f i)) →
        M.AnnihilatesAugmented g b f → b = 0 ∧ f = 0 := by
  obtain ⟨r,hr,ok⟩ := uniform_adjoint_family C
  refine ⟨r,hr,?_⟩
  intro R hR p u s M h hm g b f
  obtain ⟨hp,gap⟩ := ok R hR p u s M h hm
  exact M.smooth_augmented_cokernel h hp gap g
end Ricci5.Kummer.Forms.IndependentMarking
