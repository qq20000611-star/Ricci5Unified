import Ricci5.KummerFamilyUniform
import Ricci5.KummerApproximationTests
import Ricci5.KummerHolderWindow

import Ricci5.KummerBoundedLift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform convergence on the exterior of a fixed background.
A representative of the evaluation point in a bounded fundamental
domain suffices, independently of which window was used to reach it. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration.Physical
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness
open RealGeometry.Localize

private def exteriorLifts (P : BackgroundScale) : Set E :=
  closedBall (0:E) shapeBound ∩ ⋂ b : Tip, {p |
    gateRadius/2 ≤ radius b (quotientPoint (wrap p)) ∨
      2*P.S ≤ denominator b (quotientPoint (wrap p))}

private theorem exteriorLifts_compact (P : BackgroundScale) : IsCompact (exteriorLifts P) := by
  have proj : Continuous (fun p : E => quotientPoint (wrap p)) :=
    continuous_quotient_mk'.comp continuous_wrap
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun b => (isClosed_le continuous_const ((continuous_radius b).comp proj)).union
      (isClosed_le continuous_const ((continuous_denominator b).comp proj)))

private theorem exteriorLifts_regular {P : BackgroundScale} {p : E} (hp : p ∈ exteriorLifts P) :
    wrap p ∉ range halfPeriod := by
  rintro ⟨b,e⟩
  have h := mem_iInter.mp hp.2 b
  change gateRadius/2 ≤ radius b (quotientPoint (wrap p)) ∨
    2*P.S ≤ denominator b (quotientPoint (wrap p)) at h
  rw [← e,show quotientPoint (halfPeriod b) = tipPoint b from rfl,radius_tip,
    (denominator_zero_iff _ _).mpr rfl] at h
  rcases h with left|right
  · norm_num [gateRadius] at left
  · linarith [P.hS]

private theorem exteriorLifts_exists {P : BackgroundScale} {t : Torus} {x : E}
    {q : windowDomain t} (eqn : q.val = complexCoordinates x)
    (ex : windowParam t q ∈ exterior P.S) :
    ∃ p ∈ exteriorLifts P, wrap p = torusPoint t x := by
  obtain ⟨p,hp,lift⟩ := bounded_wrap_lift (torusPoint t x)
  have down : blowdown (windowParam t q) = quotientPoint (wrap p) := by
    change quotientPoint (t + periods q.val) = _
    rw [eqn,periods_complexCoordinates,lift]
    rfl
  refine ⟨p,⟨mem_closedBall_zero_iff.mpr ?_,mem_iInter.mpr (fun b => ?_)⟩,lift⟩
  · exact hp
  · have bound := ex b
    change ¬(radius b _ ≤ gateRadius/2 ∧ denominator b _ ≤ 2*P.S) at bound
    rw [down] at bound
    exact (not_and_or.mp bound).imp (fun hn => (lt_of_not_ge hn).le) (fun hn => (lt_of_not_ge hn).le)

private theorem exteriorLifts_holder {P : BackgroundScale} {u : OneForm} {β : ℝ}
    (D : Smoothing u β) (ha : 0 < β) (hb : β < 1) (j : I) (p : E) (hp : p ∈ exteriorLifts P) :
    UniformHolderNear β (fun n z => coneComponent (torusCoeffs (D.form n) (wrap z)) j) p := by
  let φ (z : E) := complexCoordinates (z-p)
  have origin : φ p ∈ windowDomain (wrap p) := by
    simpa only [φ,sub_self,map_zero] using! window_origin (regular_of_not_half (exteriorLifts_regular hp))
  have hs : ContDiffAt ℝ 1 φ p :=
    (complex_coordinates_smooth.contDiffAt.of_le (by simp)).comp p
      (contDiffAt_id.sub contDiffAt_const)
  have near := (D.holder_chart ha.le hb.le (.window (wrap p)) (φ p) origin).precomp ha.le hs
  apply (near.postcomp ((cone_component_smooth j).of_le (by simp))).congr
  filter_upwards [hs.continuousAt.eventually ((windowDomain_open _).mem_nhds origin)] with z hz n
  have e := torusCoeffs_translated (D.form n) (wrap p) (z:=complexCoordinates (z-p)) hz
  rw [periods_complexCoordinates,← FlatHodge.wrap_add,add_sub_cancel] at e
  exact congrArg (fun w => coneComponent w j) e

theorem window_family_uniform (P : BackgroundScale) (ν : ℝ) {u : OneForm} {β : ℝ}
    (D : Smoothing u β) (ha : 0 < β) (hb : β < 1) (j : I) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t h, h ≤ 1 → Admissible P h (.window t) → ∀ x ∈ closedBall (0:E) h,
      |sourceValues P ν (D.form n) (.window t) j x - sourceValues P ν u (.window t) j x| ≤ ε := by
  have lim (p : E) (_hp : p ∈ exteriorLifts P) :
      Tendsto (fun n => coneComponent (torusCoeffs (D.form n) (wrap p)) j) atTop
        (𝓝 (coneComponent (torusCoeffs u (wrap p)) j)) :=
    sourceValues_tendsto P ν D.tendsto_form (.window (wrap p)) j 0
  have conv := compact_family_uniform (exteriorLifts_compact P) (exteriorLifts_holder D ha hb j) ha lim
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp conv ε he] with n hn t h _ ok x hx
  obtain ⟨q,eqn,ex⟩ := ok x hx
  obtain ⟨p,hp,lift⟩ := exteriorLifts_exists eqn ex
  have bound := hn p hp
  rw [dist_comm,Real.dist_eq,lift] at bound
  have dom : complexCoordinates x ∈ windowDomain t := eqn ▸ q.property
  change |windowReal t (D.form n) j x - windowReal t u j x| ≤ ε
  rw [windowReal_at_torusPoint t _ _ _ dom,windowReal_at_torusPoint t _ _ _ dom]
  exact bound.le

end Ricci5.Kummer.Concentration.Physical

