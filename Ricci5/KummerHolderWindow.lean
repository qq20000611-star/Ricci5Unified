import Ricci5.KummerHolderFamily
import Ricci5.KummerHolderCompact
import Ricci5.KummerWindowSource

import Ricci5.KummerBoundedLift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All exterior windows of a fixed background and a whole
locally bounded Hölder family admit one common Hölder bound. A regular lift may change
its window center. The transition on the cover is a translation. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.RealGeometry.Localize
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness
open Concentration Concentration.Physical

private theorem window_on_cover (u : OneForm) (k : I) (p x : E)
    (dom : complexCoordinates x ∈ windowDomain (wrap p)) :
    windowReal (wrap p) u k x = onCover u (p+x) k := by
  simpa only [onCover,onTorus,torusPoint,FlatHodge.wrap_add] using!
    windowReal_at_torusPoint (wrap p) u k x dom

/-- The regular lift is controlled locally by the chart centered at the
point in question. Both variables of the translated field may vary. -/
private theorem lifted_holder {α : ℝ} {U : ℕ → OneForm} (ha : 0 ≤ α)
    (hold : ∀ (i : ChartIndex) (p : C2), p ∈ i.domain →
      UniformHolderNear α (fun n => representative (U n) i) p)
    (k : I) {z : E × E} (reg : wrap (z.1+z.2) ∉ range halfPeriod) :
    UniformHolderNear α (fun n (q : E × E) => onCover (U n) (q.1+q.2) k) z := by
  let p := z.1 + z.2
  let shift (q : E × E) := q.1 + q.2 - p
  let φ (q : E × E) := complexCoordinates (shift q)
  have origin : φ z ∈ windowDomain (wrap p) := by
    simpa only [φ,shift,p,sub_self,map_zero] using! window_origin (regular_of_not_half reg)
  have hs : ContDiffAt ℝ 1 φ z :=
    complex_coordinates_smooth.contDiffAt.of_le (by simp) |>.comp z
      ((contDiffAt_fst.add contDiffAt_snd).sub contDiffAt_const)
  have hc : ContDiff ℝ 1 (fun v : C2 => coneComponent v k) :=
    (cone_component_smooth k).of_le (by simp)
  have near := (hold (.window (wrap p)) (φ z) origin).precomp ha hs
  apply (near.postcomp hc).congr
  filter_upwards [hs.continuousAt.eventually ((windowDomain_open _).mem_nhds origin)] with q h n
  have e := window_on_cover (U n) k p (shift q) h
  rw [show p + shift q = q.1 + q.2 from add_sub_cancel ..] at e
  exact e.symm

private def liftPairs (P : BackgroundScale) : Set (E × E) :=
  (closedBall (0:E) shapeBound ×ˢ closedBall (0:E) 1) ∩ ⋂ b : Tip, {z |
    gateRadius/2 ≤ radius b (quotientPoint (wrap (z.1+z.2))) ∨
      2*P.S ≤ denominator b (quotientPoint (wrap (z.1+z.2)))}

private theorem liftPairs_compact (P : BackgroundScale) : IsCompact (liftPairs P) := by
  have proj : Continuous (fun z : E × E => quotientPoint (wrap (z.1+z.2))) :=
    continuous_quotient_mk'.comp (continuous_wrap.comp (continuous_fst.add continuous_snd))
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_iInter (fun b => (isClosed_le continuous_const ((continuous_radius b).comp proj)).union
      (isClosed_le continuous_const ((continuous_denominator b).comp proj))))

private theorem liftPairs_regular {P : BackgroundScale} {z : E × E} (hz : z ∈ liftPairs P) :
    wrap (z.1+z.2) ∉ range halfPeriod := by
  rintro ⟨b,e⟩
  have h := mem_iInter.mp hz.2 b
  change gateRadius/2 ≤ radius b (quotientPoint (wrap _)) ∨
    2*P.S ≤ denominator b (quotientPoint (wrap _)) at h
  rw [← e,show quotientPoint (halfPeriod b) = tipPoint b from rfl,radius_tip,
    (denominator_zero_iff _ _).mpr rfl] at h
  rcases h with left|right
  · norm_num [gateRadius] at left
  · linarith [P.hS]

theorem HolderFamily.window_values_bounded {α : ℝ}
    (D : HolderFamily α) (P : BackgroundScale) (ha : 0 < α) (hb : α ≤ 1) (k : I) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n t h, h ≤ 1 → Admissible P h (.window t) →
      CubeBound (windowReal t (D.form n) k) h α B := by
  have near (z) (hz : z ∈ liftPairs P) :=
    lifted_holder ha.le (D.holder_chart ha.le hb) k (liftPairs_regular hz)
  obtain ⟨B,pos,H⟩ := compact_family_cube_bounds (liftPairs_compact P) near ha
  refine ⟨B,pos,?_⟩
  intro n t h h1 ok
  obtain ⟨p,hp,rfl⟩ := bounded_wrap_lift t
  have inc (x : E) (hx : x ∈ closedBall (0:E) h) : (p,x) ∈ liftPairs P := by
    obtain ⟨q,eqn,ex⟩ := ok x hx
    have down : blowdown (windowParam (wrap p) q) = quotientPoint (wrap (p+x)) := by
      change quotientPoint (wrap p + periods q.val) = _
      rw [eqn,periods_complexCoordinates,FlatHodge.wrap_add]
    refine ⟨⟨mem_closedBall_zero_iff.mpr hp,closedBall_subset_closedBall h1 hx⟩,
      mem_iInter.mpr (fun b => ?_)⟩
    have ext := ex b
    change ¬(radius b _ ≤ gateRadius/2 ∧ denominator b _ ≤ 2*P.S) at ext
    rw [down] at ext
    exact (not_and_or.mp ext).imp (fun hn => (lt_of_not_ge hn).le) (fun hn => (lt_of_not_ge hn).le)
  apply (H n p h inc).congr
  intro x hx
  obtain ⟨q,e,_⟩ := ok x hx
  exact (window_on_cover (D.form n) k p x (e ▸ q.property)).symm

theorem Smoothing.window_values_bounded {u : OneForm} {α : ℝ}
    (D : Smoothing u α) (P : BackgroundScale) (ha : 0 < α) (hb : α ≤ 1) (k : I) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n t h, h ≤ 1 → Admissible P h (.window t) →
      CubeBound (windowReal t (D.form n) k) h α B :=
  HolderFamily.window_values_bounded D.family P ha hb k

end Ricci5.Kummer.RealGeometry.Localize
