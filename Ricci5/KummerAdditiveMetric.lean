import Ricci5.KummerPrescribedVolume
import Ricci5.KummerBalancedVolume
import Ricci5.KummerNormalizedArea
import Ricci5.KummerAllQuadraticScales

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Independent exceptional periods at the same prescribed volume.
An explicit radial adjustment of all sixteen input parameters cancels
the common homothety in the area formula. -/
noncomputable section
open Metric Filter Topology MeasureTheory
namespace Ricci5.Kummer.RealGeometry
open Concentration DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

def balancedMetric {m : ℝ} (hm : 0 < m) (P : BackgroundScale) (u : Tip → ℝ) :=
  markedNormalized hm P (balanceMap P u)

theorem balancedMetric_volume {m : ℝ} (hm : 0 < m) (P : BackgroundScale) (u : Tip → ℝ) :
    (∫ _ : Resolved, (1:ℝ) ∂riemannianVolumeMeasure (I:=realModel) (M:=Resolved)
      (balancedMetric hm P u)) = m := markedNormalized_volume hm P _

theorem balanced_area {m : ℝ} (hm : 0 < m) {P : BackgroundScale}
    (sm : SmallScale P capScaleThreshold)
    {u : Tip → ℝ} (hu : u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8)) (b : Tip) (side : Bool) :
    markedArea (balancedMetric hm P u) b side =
      initialFactor m P * (P.a^2 * (Real.pi + u b)) := by
  have pos := balanceRoot_pos P hu
  rw [balancedMetric,marked_normalized_formula hm sm (balanceMap_mem P hu),balanced_factor m sm hu,
    balanceMap,add_sub_cancel]
  field_simp

def areaInput (m : ℝ) (P : BackgroundScale) (u : Tip → ℝ) :=
  (initialFactor m P)⁻¹ • u

theorem areaInput_mem {m : ℝ} (hm : 0 < m) {P : BackgroundScale}
    {u : Tip → ℝ} (hu : u ∈ closedBall (0 : Tip → ℝ) (initialFactor m P * (Real.pi/8))) :
    areaInput m P u ∈ closedBall (0 : Tip → ℝ) (Real.pi/8) := by
  have hc := initialFactor_pos hm P
  rw [mem_closedBall,dist_zero_right] at hu ⊢
  rw [areaInput,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),
    inv_mul_le_iff₀ hc]
  exact hu

theorem uniform_areaInput_radius (m : ℝ) (hm : 0 < m) :
    ∃ r : ℝ, 0 < r ∧ ∀ P : BackgroundScale, r ≤ initialFactor m P * (Real.pi/8) := by
  obtain ⟨V,_,hv,_,law⟩ := actual_volume_formula
  refine ⟨Real.sqrt (m/V)*(Real.pi/8),by positivity,?_⟩
  intro P
  have h := (actualVolume_lt_reference P).le.trans_eq (law P).1
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hm.le (actualVolume_positive P) h))
    (by positivity)

def additiveMetric {m : ℝ} (hm : 0 < m) (P : BackgroundScale) (u : Tip → ℝ) :=
  balancedMetric hm P (areaInput m P u)

theorem additiveMetric_area {m : ℝ} (hm : 0 < m) {P : BackgroundScale}
    (sm : SmallScale P capScaleThreshold)
    {u : Tip → ℝ} (hu : u ∈ closedBall (0 : Tip → ℝ) (initialFactor m P * (Real.pi/8)))
    (b : Tip) (side : Bool) :
    markedArea (additiveMetric hm P u) b side =
      markedArea (additiveMetric hm P 0) b side + P.a^2 * u b := by
  have pos := initialFactor_pos hm P
  have hz : (0 : Tip → ℝ) ∈ closedBall 0 (initialFactor m P * (Real.pi/8)) :=
    mem_closedBall_self (by positivity)
  rw [additiveMetric,additiveMetric,balanced_area hm sm (areaInput_mem hm hu),
    balanced_area hm sm (areaInput_mem hm hz)]
  simp only [areaInput,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_zero,add_zero]
  field_simp

def additivePeriods {m : ℝ} (hm : 0 < m) (P : BackgroundScale)
    (side : Bool) (u : Tip → ℝ) := fun b => markedArea (additiveMetric hm P u) b side

theorem additivePeriods_derivative {m : ℝ} (hm : 0 < m) {P : BackgroundScale}
    (sm : SmallScale P capScaleThreshold)
    {u : Tip → ℝ} (hu : u ∈ ball (0 : Tip → ℝ) (initialFactor m P * (Real.pi/8))) (side : Bool) :
    HasFDerivAt (additivePeriods hm P side)
      (P.a^2 • ContinuousLinearMap.id ℝ (Tip → ℝ)) u := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul (P.a^2)).const_add (additivePeriods hm P side 0)
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hu] with v hv
  exact funext fun b => additiveMetric_area hm sm (ball_subset_closedBall hv) b side

theorem cut_independent_areas {m : ℝ} (hm : 0 < m) :
    ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧
    ∀ R ∈ Set.Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a = R^8 ∧ P.S = R^2 ∧
    ∀ u ∈ ball (0 : Tip → ℝ) ρ,
      (∫ _ : Resolved, (1:ℝ) ∂riemannianVolumeMeasure (I:=realModel) (M:=Resolved)
        (additiveMetric hm P u)) = m ∧
      (∀ b side, markedArea (additiveMetric hm P u) b side =
        markedArea (additiveMetric hm P 0) b side + P.a^2 * u b) ∧
      ∀ side, HasFDerivAt (additivePeriods hm P side)
        (P.a^2 • ContinuousLinearMap.id ℝ (Tip → ℝ)) u := by
  obtain ⟨ρ,hρ,bound⟩ := uniform_areaInput_radius m hm
  obtain ⟨s,hs,scale⟩ := small_background_scales
  obtain ⟨r,hr,small⟩ := Variational.eighth_radius_data capScaleThreshold_pos
  refine ⟨min r s,ρ,lt_min hr hs,hρ,?_⟩
  intro R hR
  obtain ⟨P,a,S⟩ := scale R ⟨hR.1,hR.2.trans_le (min_le_right _ _)⟩
  have sm := (small R ⟨hR.1,hR.2.trans_le (min_le_left _ _)⟩ P a S).2.1
  refine ⟨P,a,S,?_⟩
  intro u hu
  have hit := ball_subset_ball (bound P) hu
  exact ⟨balancedMetric_volume hm P _,additiveMetric_area hm sm (ball_subset_closedBall hit),
    additivePeriods_derivative hm sm hit⟩

end Ricci5.Kummer.RealGeometry
