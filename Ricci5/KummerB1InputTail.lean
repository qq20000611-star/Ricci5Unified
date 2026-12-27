import Ricci5.KummerB1InputWeight

/-! The tail estimate on the complement of the closed neighborhood in physical length units. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
open PeriodChart
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

open FibreWeight
namespace Length

variable [FlatShape] {c C : ℝ} {d : ModeConstants c C}
    {φ : Labels → Labels} {U : Set Labels} {M : ℕ → ℝ} {u p : Labels}
    {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R}

theorem Substitution.integrable (h : Substitution φ U d.ball M)
    (g : ControlledModes d p s) (hu : u ∈ U) (b : Tip) (j : Fin 3) (l : List Labels)
    {E : TangentBases} (he : (s (φ u)).orthonormal E) :
    Integrable (weightedLabelSquare (s ∘ φ) b j l u E) flatMeasure := by
  have c : Continuous (fun y => radiusAt (R^8) y ^ 2) :=
    ((fourth_continuous (R^8)).rpow_const (fun _ => Or.inr (by norm_num))).pow 2
  exact (c.mul (h.square_continuous g hu b j l he)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem inputMass_bound (a : ModeConstants c C) (M : ℕ → ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {φ U}, Substitution φ U a.ball M →
    ∀ {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R} {p u : Labels},
      ControlledModes a p s → R^8 ∈ Ioc (0:ℝ) 1 → u ∈ U →
      ∀ (b : Tip) (j : Fin 3) (l : List Labels), ShortLabels l → l.length = n →
      ∀ E : TangentBases, (s (φ u)).orthonormal E → ∀ r : ℝ, 0 < r →
        labelTailMass (s ∘ φ) b j l u E r ≤ K * (R^8)^4 * (1/r^2 + 1) := by
  obtain ⟨B,L,bp,lp,bd⟩ := inputWeighted_bound a M n
  obtain ⟨U,up,est⟩ := tailEnvelope_integral lp
  refine ⟨B*U/2,by positivity,?_⟩
  intro φ U sub P R s p u h hr hu b j l sh len E he r rp
  have i := (sub.integrable h hu b j l he).indicator (tipTail_meas b r)
  obtain ⟨it,bt⟩ := est _ hr r rp
  have nn : 0 ≤ B * (R^8)^4 := by positivity
  have le : (tipTail b r).indicator (weightedLabelSquare (s ∘ φ) b j l u E) ≤ᵐ[flatMeasure]
      fun y => B * (R^8)^4 * tailEnvelope L (R^8) r y := by
    filter_upwards with y
    by_cases hy : y ∈ tipTail b r
    · rw [indicator_of_mem hy]
      exact bd sub h hr.2 hu b j l sh len E he r y hy
    rw [indicator_of_notMem hy]
    exact mul_nonneg nn (tailEnvelope_nonneg lp _ _ _)
  rw [labelTailMass,←integral_indicator (tipTail_meas b r),kummerVolume_integral]
  apply (div_le_div_of_nonneg_right (integral_mono_ae i (it.const_mul (B*(R^8)^4)) le)
    (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [integral_const_mul]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bt nn)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem inputTail_bound (a : ModeConstants c C) (M : ℕ → ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {φ U}, Substitution φ U a.ball M →
    ∀ {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R} {p u : Labels},
      ControlledModes a p s → R^8 ∈ Ioc (0:ℝ) 1 → u ∈ U → TensorLabelTail (s ∘ φ) u n K := by
  obtain ⟨D,dp,f⟩ := inputMass_bound a M n
  refine ⟨Real.sqrt D,Real.sqrt_nonneg _,?_⟩
  intro φ U sub P R s p u h hr hu b j l sh len E he N hp
  have ap := hr.1
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (f sub h hr hu b j l sh len E he (N*R^8) (mul_pos hp ap)).trans ?_⟩
  rw [mul_pow (Real.sqrt D),Real.sq_sqrt dp,mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ dp
  generalize R^8 = t at ap ⊢
  calc
    _ = (t/N)^2 + (t^2)^2 := by field_simp
    _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ t/N by positivity) (sq_nonneg t)]


theorem inputClosedTail (d : ModeConstants c C) (M : ℕ → ℝ)
    {l : ℝ} (hl : 0 < l) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {φ U}, Substitution φ U d.ball M →
    ∀ {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R} {p u : Labels} {ε : ℝ},
      GluingFamily d ε p s → u ∈ U → ClosedTail l (l*R^8) (s ∘ φ) u n K := by
  obtain ⟨K,kp,get⟩ := inputTail_bound d M n
  refine ⟨K * max 1 l⁻¹, mul_nonneg kp (le_max_of_le_left zero_le_one),?_⟩
  intro φ U h P R s p u ε g hu b j v sh len E he N hn hs f
  have htail := tail hl kp (get h g.toControlledModes g.scale hu)
  have sub := outside_subset hl (mul_pos hn (mul_pos hl g.scale.1)).le hs b
  have int : IntegrableOn f (tipTail b (N*(l*R^8)/l)) (measure l) := by
    have t := h.integrable g.toControlledModes hu b j v ((frame_iff hl (s (φ u)) _).mp he)
    apply Integrable.integrableOn
    apply ((((t.const_mul (l^2)⁻¹).smul_measure (c:=(2:ENNReal)⁻¹) (by simp)).smul_measure
      (c:=ENNReal.ofReal (l^4)) ENNReal.ofReal_ne_top)).congr
    filter_upwards with y
    rw [weightedLabelSquare,square_scale]
    dsimp only [f,scaleRadius]
    field_simp
  refine ⟨int.mono_set sub,le_trans (Real.sqrt_le_sqrt ?_) (htail b j v sh len E he N hn)⟩
  apply setIntegral_mono_set int _ (ae_of_all _ fun _ => @sub _)
  filter_upwards with y
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Length
end Ricci5.Kummer.Forms.IndependentMarking
