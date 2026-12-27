import Ricci5.KummerAreaMixedBound

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2, line 544. For the actual cut radial family, the entire error
and all its parameter and spatial derivatives have fourth-power
decay in the geometric radius. No derivative of the label is taken. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

open GaugeWeight

def AreaDecay {κ : Type} (δ r C : ℝ) (l : List (Option I))
    (f : BackgroundScale → SchauderPatch → κ → ℝ × E → ℝ) : Prop :=
  ∀ {P : BackgroundScale} {A : SchauderPatch} {y : Resolved},
    SmallScale P r → A.valid P y δ → ∀ b ∈ ball (1:ℝ) (1/2),
    ∀ i, ∀ x ∈ ball A.center δ,
      |mixD l (f P A i) (b,x)| ≤ C * (P.a / radiusAt P.a y)^4 ∧
      ∀ z ∈ ball A.center δ,
        |mixD l (f P A i) (b,x) - mixD l (f P A i) (b,z)| ≤
          C * (P.a / radiusAt P.a y)^4 * dist x z

set_option maxHeartbeats 1200000 in
theorem scaled_profile_decay {κ : Type} [Fintype κ] {δ : ℝ} (hd : 0 < δ) (le : δ ≤ 1/4)
    {f : BackgroundScale → SchauderPatch → κ → ℝ × E → ℝ}
    {H : AreaLabel → κ → ℝ × E → ℝ}
    (smooth : ∀ {ε : ℝ}, SmoothMetricBox (areaLabels ε δ) areaCenter 1 (1/2) δ areaProfile →
      ∀ z ∈ chartCylinder (areaLabels ε δ) areaCenter 1 (1/2) δ, ∀ i,
        ContDiffAt ℝ (⊤ : ℕ∞) (fun w : (ℝ × AreaLabel) × E => H w.1.2 i (w.1.1,w.2)) z)
    (factor : ∀ {P : BackgroundScale} {A : SchauderPatch} {b : ℝ} {y : Resolved},
      SmallScale P capScaleThreshold → A.valid P y δ → b ∈ ball (1:ℝ) (1/2) →
      ∀ {x : E}, x ∈ ball A.center δ → ∀ i l,
        mixD l (f P A i) (b,x) =
          (P.a / A.scale P)^4 * mixD l (H (areaLabel P A) i) (b,x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ l : List (Option I), ∃ C : ℝ, 0 < C ∧ AreaDecay δ r C l f := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  have family := box hd le
  obtain ⟨K,hk,ratio⟩ := area_scale_bound hd
  refine ⟨min ε (min 1 capScaleThreshold),lt_min he (lt_min one_pos capScaleThreshold_pos),?_⟩
  intro l
  obtain ⟨M,hm,bounds⟩ := mixed_profile_bound (H:=H) (smooth family) family.compact family.centers l
  refine ⟨K*M,mul_pos hk hm,?_⟩
  intro P A y small valid b hb i x hx
  have red {a : ℝ} (h : min ε (min 1 capScaleThreshold) ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have sc := red ((min_le_right _ _).trans (min_le_right _ _))
  have a1 := (red ((min_le_right _ _).trans (min_le_left _ _))).1.le
  have mem := areaLabel_mem (red (min_le_left _ _)) valid
  have norm := bounds (areaLabel P A) mem b (ball_subset_closedBall hb) i
  rw [areaLabel_center] at norm
  obtain ⟨val,osc⟩ := norm x (ball_subset_closedBall hx)
  have eq := fun z (hz : z ∈ ball A.center δ) =>
    factor sc valid hb hz i l
  let t := (P.a / A.scale P)^4
  have pos : 0 ≤ t := by unfold t; positivity
  have size : t * M ≤ K*M * (P.a / radiusAt P.a y)^4 := by
    rw [mul_right_comm K M]
    exact mul_le_mul_of_nonneg_right (ratio a1 valid) hm.le
  constructor
  · rw [eq x hx,abs_mul,abs_of_nonneg pos]
    exact (mul_le_mul_of_nonneg_left val pos).trans size
  · intro z hz
    rw [eq x hx,eq z hz,← mul_sub,abs_mul,abs_of_nonneg pos]
    apply (mul_le_mul_of_nonneg_left (osc z (ball_subset_closedBall hz)) pos).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right size dist_nonneg

theorem area_error_decay {δ : ℝ} (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r : ℝ, 0 < r ∧ ∀ l : List (Option I), ∃ C : ℝ, 0 < C ∧
      AreaDecay δ r C l (fun P A (ij : I × I) => areaEntryError P A ij.1 ij.2) := by
  apply scaled_profile_decay hd le (H:=fun q ij => excessEntry q ij.1 ij.2)
  · intro ε _ z hz ij
    exact relative_profile_smooth le z hz ij.1 ij.2
  · intro P A b y small valid hb x hx ij l
    exact area_mixed_factor small valid le hb hx ij.1 ij.2 l

theorem area_mixed_decay {δ : ℝ} (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ r : ℝ, 0 < r ∧ ∀ l : List (Option I), l ≠ [] →
      ∃ C : ℝ, 0 < C ∧ AreaDecay δ r C l (fun P A (ij : I × I) => areaEntry P A ij.1 ij.2) := by
  obtain ⟨r,hr,H⟩ := area_error_decay hd le
  refine ⟨r,hr,?_⟩
  intro l ne
  obtain ⟨C,hc,h⟩ := H l
  refine ⟨C,hc,?_⟩
  rintro P A y small valid b hb ⟨i,j⟩ x hx
  have e : mixD l (areaEntryError P A i j) = mixD l (areaEntry P A i j) :=
    mixD_sub_const _ ((1 : Square) i j) l ne
  rw [← e]
  exact h small valid b hb (i,j) x hx

end Ricci5.Kummer.RealGeometry
