import Ricci5.KummerTipwiseDescent
import Ricci5.KummerSitePatchAt
import Ricci5.KummerHomotheticCharts
import Ricci5.KummerMarkedMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single physical parametrization serves every choice of the sixteen
periods. The support of the covector readings identifies the tip of
each image point unless the metric is already flat there. -/
noncomputable section
open Set Filter Topology Function Metric
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {δ : ℝ}

set_option maxHeartbeats 1200000 in
theorem patch_area_pullback (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (le : δ ≤ 1/4)
    (y : Resolved) (x : R) (hx : x ∈ ball (p y).center δ) :
    ∃ F : R → Resolved, (x = (p y).center → F x = y) ∧
      ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,R) realModel (⊤ : ℕ∞) F z ∧ PatchAt P (p y) (F z) ∧
        ∀ b ∈ ball (1:ℝ) (1/2), ∀ i j : Fin 4,
          (p y).scale P ^ 2 * areaPath P p b y z i j =
            (smoothMetric (capScaleChange P b)).inner (F z)
              (mfderiv 𝓘(ℝ,R) realModel F z (ax i))
              (mfderiv 𝓘(ℝ,R) realModel F z (ax j)) := by
  have ref := areaPath_regular_at sm valid le (mem_ball_self (by norm_num : (0:ℝ) < 1/2)) y x hx
  obtain ⟨s⟩ := area_site (capScaleChange_S P 1) (valid y) hx ref.positive
  obtain ⟨q,hq,_⟩ := s.data.self_of_nhds
  let _ : Nonempty s.index.domain := ⟨q⟩
  let F := s.index.chart.symm ∘ s.param
  refine ⟨F,?_,?_⟩
  · intro center
    change s.index.chart.symm (s.param x) = y
    rw [hq,s.index.chart_symm_param q]
    apply center_site_eq (valid y) hd
    rw [← center]
    exact site_read_point s q hq
  let D := (LinearEquiv.ofBijective (fderiv ℝ s.param x).toLinearMap s.bij).toContinuousLinearEquiv
  have unit : (fderiv ℝ s.param x).IsInvertible := ⟨D,rfl⟩
  have near := (s.smooth.self_of_nhds.continuousAt_fderiv (by simp)).eventually unit.eventually_nhds
  filter_upwards [isOpen_ball.mem_nhds hx,near,eventually_eventually_nhds.mpr s.data,
    eventually_eventually_nhds.mpr s.smooth] with z hz nz data smooth
  obtain ⟨r,hr,_⟩ := data.self_of_nhds
  have inside : s.param z ∈ s.index.domain := hr.symm ▸ r.property
  let w := fun f => (p y).read P 1 f
  let g := fun b t => (p y).scale P ^ 2 • areaPath P p b y t
  let sz : RoughSite (capScaleChange P 1) (g 1) w z :=
    ⟨s.index,s.param,smooth,nz.bijective,data⟩
  refine ⟨RoughSite.local_smooth s.index s.param z smooth.self_of_nhds inside,?_,?_⟩
  · change PatchAt P (p y) (s.index.chart.symm (s.param z))
    rw [hr,s.index.chart_symm_param r]
    exact site_patch_at (valid y) hz sz r hr
  intro b hb i j
  have sites : ∀ᶠ t in 𝓝 z, Nonempty (RoughSite (capScaleChange P b) (g b) w t) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with t ht
    exact area_site (capScaleChange_S P b) (valid y) ht
      (areaPath_regular_at sm valid le hb y t ht).positive
  let t := sz.replaceMetric sites
  let _ : Nonempty t.index.domain := ⟨q⟩
  exact t.pullback.self_of_nhds.2.2.1 i j

theorem tipwise_chart_pullback (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (le : δ ≤ 1/4)
    (y : Resolved) (x : R) (hx : x ∈ ball (p y).center δ) :
    ∃ F : R → Resolved, (x = (p y).center → F x = y) ∧
      ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,R) realModel (⊤ : ℕ∞) F z ∧
        ∀ u : Tip → ℝ, (∀ b, areaCoordinate (u b) ∈ ball (1:ℝ) (1/2)) →
          ∀ (c : ℝ) (i j : Fin 4),
          (p y).scale P ^ 2 * scaledCharts (tipwisePath P p (areaCoordinate ∘ u)) c y z i j =
            c * (markedMetric P u).inner (F z)
              (mfderiv 𝓘(ℝ,R) realModel F z (ax i))
              (mfderiv 𝓘(ℝ,R) realModel F z (ax j)) := by
  obtain ⟨F,center,chart⟩ := patch_area_pullback sm valid hd le y x hx
  refine ⟨F,center,?_⟩
  filter_upwards [chart] with z hz
  obtain ⟨smooth,zone,pull⟩ := hz
  refine ⟨smooth,?_⟩
  intro u hu c i j
  have pair (v w : TangentSpace realModel (F z)) :
      (markedMetric P u).inner (F z) v w =
        (smoothMetric (markedScale P u y)).inner (F z) v w := by
    rw [markedMetric_pair,smoothMetric_pair]
    rcases patch_point_pair (valid y) hd zone with same | ext
    · rw [markedScale,markedScale,same]
    · exact (exterior_pairing_eq P _ (markedScale_cut P u (F z)) ext v w).trans
        (exterior_pairing_eq P _ (markedScale_cut P u y) ext v w).symm
  rw [pair,markedScale,periodBackground,← pull _ (hu (tipAt y)) i j]
  exact mul_left_comm _ _ _

end Ricci5.Kummer.RealGeometry
