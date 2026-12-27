import Ricci5.KummerCriticalGauge

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Transfer the estimates to the prescribed periods without an additional lower bound on raw periods. -/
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
open private component_bound from Ricci5.KummerFramingEstimates

theorem period_preimage_le (M : IndependentMarking) {p u v : Labels} {s : Tip → Bool}
    {a : ℝ} (ha : 0 < a) (h : M.Realizes (relativePeriod a p v) s) {A : Mat}
    (hn : A * intersection (relativePeriod a p v) * Aᵀ = 1)
    (periods : ∀ b side i, (∫ z : ℂ, M.axisDensity (A i) b side z) = relativePeriod a p u b i)
    (b : Tip) : magnitude (p b+v b) ≤ magnitude (p b+u b) := by
  have ax : A *ᵥ relativePeriod a p v b = relativePeriod a p u b := by
    funext i
    exact (M.axis_period h (A i) b false).symm.trans (periods b false i)
  have r : A * (intersection (relativePeriod a p v) * Aᵀ) = 1 := (mul_assoc _ _ _).symm.trans hn
  have l : A⁻¹ * A = 1 := by rw [Matrix.inv_eq_right_inv r]; exact mul_eq_one_comm.mp r
  have inv : A⁻¹ *ᵥ relativePeriod a p u b = relativePeriod a p v b := by
    rw [←ax,mulVec_mulVec,l,one_mulVec]
  have cmp := normalizer_inverse_nonexpansive hn (relativePeriod a p u b)
  rw [inv] at cmp
  have len (w : Period) : w ⬝ᵥ w = (magnitude w)^2 := by
    rw [magnitude_sq,horizontal_sq,dotProduct,Fin.sum_univ_three]
    ring
  rw [len,len,relativePeriod,relativePeriod,magnitude_scale _ (pow_pos ha 2),
    magnitude_scale _ (pow_pos ha 2)] at cmp
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  exact le_of_sq_le_sq cmp (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

theorem prescribed_critical_estimates {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r, ∀ (p u v : Labels) (s : Tip → Bool)
      (M : IndependentMarking) (A : Mat), (∀ b, magnitude (p b) ≤ C) →
      u ∈ ball (0:Labels) (d/2) → M.Realizes (relativePeriod (R^8) p v) s →
      A * intersection (relativePeriod (R^8) p v) * Aᵀ = 1 →
      (∀ b side i, (∫ z : ℂ, M.axisDensity (A i) b side z) = relativePeriod (R^8) p u b i) →
      ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (criticalCut R) ∧
      (∀ y, |(M.wedgeDensity y).det-1| ≤ 1/8) ∧
      ∀ (g : GaugeMetric) (β : SmoothPotentialTriple), M.SolvesBalanceStep g A originTriple β →
      (∫ y, criticalWeight (R^8) y * M.positiveTotal β y ∂flatMeasure) ≤ B*(errorSize (R^8))^2 := by
  have hn : (closedBall (0:Period) (C+d)).Nonempty :=
    ⟨0,mem_closedBall_self (by positivity)⟩
  obtain ⟨q,_,top⟩ := (isCompact_closedBall _ _).exists_isMaxOn hn PoleFrame.mag_cont.continuousOn
  obtain ⟨B,bp,get⟩ := uniform_first_critical (magnitude q)
  obtain ⟨H,_,err⟩ := determinant_error (magnitude q)
  obtain ⟨r,rp,smooth⟩ := smooth_criticalCut
  have ct : Continuous (fun R : ℝ => H * R^28) := continuous_const.mul (continuous_id.pow 28)
  have ev : ∀ᶠ R in 𝓝 (0:ℝ), H * R^28 < 1/8 :=
    ct.continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨t,tp,inc⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨B,min r (min t 1),bp,lt_min rp (lt_min tp one_pos),?_⟩
  intro R hr p u v s M A hp hu h norm periods
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hr.2
  obtain ⟨rs,ru⟩ := lt_min_iff.mp rt
  have band (b : Tip) : magnitude (p b+v b) ≤ magnitude q := by
    apply (M.period_preimage_le (pow_pos hr.1 8) h norm periods b).trans
    have pb : ‖p b‖ ≤ C := by
      apply (pi_norm_le_iff_of_nonneg hC.le).mpr
      intro i
      rw [Real.norm_eq_abs]
      exact (component_bound _ _).trans (hp b)
    have ub : ‖u b‖ ≤ d := (norm_le_pi_norm u b).trans
      ((mem_ball_zero_iff.mp hu).le.trans (by linarith))
    exact top (mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (add_le_add pb ub)))
  have small : H*R^28 < 1/8 := inc (mem_ball_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos hr.1]; exact rs))
  have close (y) := (err R ⟨hr.1,ru.le⟩ p v s M h band y).2.1.trans small.le
  exact ⟨smooth R ⟨hr.1,rl⟩,close,get R ⟨hr.1,ru.le⟩ p v s M h band
    (fun y => (close y).trans (by norm_num)) A norm⟩

end Ricci5.Kummer.Forms.IndependentMarking
