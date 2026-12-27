import Ricci5.KummerActualHomothety
import Ricci5.KummerPeriodVolume
import Ricci5.KummerHomotheticEquation
import Ricci5.KummerAreaSite
import Ricci5.KummerJetActionLinear
import Ricci5.KummerSitePullback
import Ricci5.KummerSiteCenter
import Ricci5.KummerEnergySeparated

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On each fixed patch a single local parametrization reads all
periods and all positive homotheties. Recovering the physical pullback
requires the square of the reference patch scale. -/
noncomputable section
open Set Filter Topology Function Metric
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric

/-- Equality on arbitrary one-form tests lets us use the reference
coordinates for a different background metric. -/
def RoughSite.replaceMetric {P Q : BackgroundScale} {g h : R → Mat}
    {w : OneForm → R → R} {x : R} (s : RoughSite P g w x)
    (sites : ∀ᶠ z in 𝓝 x, Nonempty (RoughSite Q h w z)) :
    RoughSite Q h w x where
  index := s.index
  param := s.param
  smooth := s.smooth
  bij := s.bij
  data := by
    filter_upwards [s.data, sites] with z hz hsite
    obtain ⟨p,hp,_,form⟩ := hz
    obtain ⟨t⟩ := hsite
    obtain ⟨q,_,metric,test⟩ := t.data.self_of_nhds
    refine ⟨p,hp,⟨metric.positive,?_⟩,form⟩
    intro v
    exact (metric.energy v).trans (energy_separated Q fun f =>
      (test f v).symm.trans (form f v))

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {δ : ℝ}

set_option maxHeartbeats 1200000 in
theorem period_chart_pullback (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4) (y : Resolved) (x : R)
    (hx : x ∈ ball (p y).center δ) :
    ∃ F : R → Resolved, (x = (p y).center → F x = y) ∧
      ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,R) realModel (⊤ : ℕ∞) F z ∧
        ∀ u, areaCoordinate u ∈ ball (1:ℝ) (1/2) → ∀ (c : ℝ) (hc : 0 < c) (i j : Fin 4),
          (p y).scale P ^ 2 * scaledCharts (areaPath P p (areaCoordinate u)) c y z i j =
            (homotheticMetric (periodBackground P u) c hc).inner (F z)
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
    apply center_site_eq (valid y) (dist_nonneg.trans_lt (mem_ball.mp hx))
    rw [← center]
    exact site_read_point s q hq
  let D := (LinearEquiv.ofBijective (fderiv ℝ s.param x).toLinearMap s.bij).toContinuousLinearEquiv
  have unit : (fderiv ℝ s.param x).IsInvertible := ⟨D,rfl⟩
  have near := (s.smooth.self_of_nhds.continuousAt_fderiv (by simp)).eventually unit.eventually_nhds
  filter_upwards [isOpen_ball.mem_nhds hx,near,eventually_eventually_nhds.mpr s.data,
    eventually_eventually_nhds.mpr s.smooth] with z hz nz data smooth
  obtain ⟨r,hr,_⟩ := data.self_of_nhds
  have inside : s.param z ∈ s.index.domain := hr.symm ▸ r.property
  refine ⟨RoughSite.local_smooth s.index s.param z smooth.self_of_nhds inside,?_⟩
  intro u hu c hc i j
  let g := fun t => (p y).scale P ^ 2 • areaPath P p (areaCoordinate u) y t
  let w := fun f => (p y).read P 1 f
  have sites : ∀ᶠ t in 𝓝 z, Nonempty (RoughSite (periodBackground P u) g w t) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with t ht
    exact area_site (capScaleChange_S P (areaCoordinate u)) (valid y) ht
      (areaPath_regular_at sm valid le hu y t ht).positive
  let sz : RoughSite (capScaleChange P 1)
      (fun t => (p y).scale P ^ 2 • areaPath P p 1 y t) w z :=
    ⟨s.index,s.param,smooth,nz.bijective,data⟩
  let t := sz.replaceMetric sites
  let _ : Nonempty t.index.domain := ⟨q⟩
  have eq : g z i j = (smoothMetric (periodBackground P u)).inner (F z)
      (mfderiv 𝓘(ℝ,R) realModel F z (ax i)) (mfderiv 𝓘(ℝ,R) realModel F z (ax j)) :=
    t.pullback.self_of_nhds.2.2.1 i j
  rw [homotheticMetric_pair, ← eq]
  change (p y).scale P ^ 2 * (c * areaPath P p (areaCoordinate u) y z i j) =
    c * ((p y).scale P ^ 2 * areaPath P p (areaCoordinate u) y z i j)
  exact mul_left_comm _ _ _

end Ricci5.Kummer.RealGeometry
