import Ricci5.KummerPhysicalProblem

import Ricci5.KummerBoundedLift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. Smooth covectors pulled to the covering torus away from its
sixteen fixed points. Use a compact family of lifts for a fixed scale. -/
noncomputable section
open Set Filter Topology Function Metric
open scoped ENNReal
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness
namespace Physical

private theorem window_germ (u : OneForm) (j : I) (q : E) {x : E}
    (dom : complexCoordinates x∈windowDomain (wrap q)) :
    windowReal (wrap q) u j =ᶠ[𝓝 x] fun y => onCover u (q+y) j := by
  filter_upwards [((windowDomain_open _).preimage complexCoordinates.continuous).mem_nhds dom] with y hy
  simpa only [onCover,onTorus,torusPoint,FlatHodge.wrap_add] using! windowReal_at_torusPoint (wrap q) u j y hy

theorem cover_component_smooth {u : OneForm} (hu : SmoothInCharts u) (j : I) {v : E}
    (reg : wrap v∉range halfPeriod) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => onCover u y j) v := by
  have origin : complexCoordinates (0:E)∈windowDomain (wrap v) := window_origin (regular_of_not_half reg)
  have op := (windowDomain_open (wrap v)).preimage complexCoordinates.continuous
  have sm := ((hu.window (wrap v) j) 0 origin).contDiffAt (op.mem_nhds origin)
  have tr : Tendsto (fun z : E => z-v) (𝓝 v) (𝓝 0) := by simpa using! (continuous_id.sub (continuous_const (y:=v))).tendsto v
  have e : (fun z => windowReal (wrap v) u j (z-v)) =ᶠ[𝓝 v] (fun y => onCover u y j) := by
    filter_upwards [tr.eventually (window_germ u j v origin)] with z hz
    simpa only [add_sub_cancel] using! hz
  have trsm : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => z-v) v := contDiffAt_id.sub contDiffAt_const
  have base : ContDiffAt ℝ (⊤ : ℕ∞) (windowReal (wrap v) u j) (v-v) := by simpa only [sub_self] using! sm
  exact (ContDiffAt.comp (g:=windowReal (wrap v) u j) (f:=fun z : E => z-v) v base trsm).congr_of_eventuallyEq e.symm

theorem cover_smooth {u : OneForm} (hu : SmoothInCharts u) {v : E}
    (reg : wrap v∉range halfPeriod) : ContDiffAt ℝ (⊤ : ℕ∞) (onCover u) v :=
  contDiffAt_pi.mpr fun j => cover_component_smooth hu j reg

private def windowSet (P : BackgroundScale) : Set (E × E) :=
  (closedBall (0:E) shapeBound ×ˢ closedBall (0:E) 1) ∩ ⋂ b : Tip, {z |
    gateRadius/2≤radius b (quotientPoint (wrap (z.1+z.2))) ∨ 2*P.S≤denominator b (quotientPoint (wrap (z.1+z.2)))}

private theorem compact_windowSet (P : BackgroundScale) : IsCompact (windowSet P) := by
  have proj : Continuous (fun z : E × E => quotientPoint (wrap (z.1+z.2))) :=
    continuous_quotient_mk'.comp (continuous_wrap.comp (continuous_fst.add continuous_snd))
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_iInter (fun b => (isClosed_le continuous_const ((continuous_radius b).comp proj)).union
      (isClosed_le continuous_const ((continuous_denominator b).comp proj))))

theorem window_values_bounded (P : BackgroundScale) {u : OneForm} (hu : SmoothInCharts u) {α : ℝ}
    (hα : α≤1) (k : I) : ∃ B : ℝ, 0≤B ∧ ∀ t h, h≤1 → Admissible P h (.window t) →
      CubeBound (windowReal t u k) h α B := by
  have sm (z : E × E) (hz : z∈windowSet P) : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : E × E => onCover u (q.1+q.2) k) z := by
    have reg : wrap (z.1+z.2)∉range halfPeriod := by
      rintro ⟨b,e⟩
      have bound := mem_iInter.mp hz.2 b
      change gateRadius/2≤radius b (quotientPoint (wrap _)) ∨ 2*P.S≤denominator b (quotientPoint (wrap _)) at bound
      rw [←e,show quotientPoint (halfPeriod b)=tipPoint b from rfl,radius_tip,(denominator_zero_iff _ _).mpr rfl] at bound
      rcases bound with left|right
      · norm_num [gateRadius] at left
      · linarith [P.hS]
    exact ContDiffAt.comp (f:=fun p : E × E => p.1+p.2) (g:=fun y => onCover u y k) z
      (cover_component_smooth hu k reg) (contDiffAt_fst.add contDiffAt_snd)
  obtain ⟨B,hB,H⟩ := compact_cube_bounds (compact_windowSet P) sm hα
  refine ⟨B,hB,?_⟩
  intro t h h1 ok
  obtain ⟨p,hp,rfl⟩ := bounded_wrap_lift t
  have inc (x : E) (hx : x∈closedBall (0:E) h) : (p,x)∈windowSet P := by
    obtain ⟨q,eqn,ex⟩ := ok x hx
    have down : blowdown (windowParam (wrap p) q)=quotientPoint (wrap (p+x)) := by
      change quotientPoint (wrap p+periods q.val)=_
      rw [eqn,periods_complexCoordinates,FlatHodge.wrap_add]
    refine ⟨⟨mem_closedBall_zero_iff.mpr hp,closedBall_subset_closedBall h1 hx⟩,mem_iInter.mpr (fun b => ?_)⟩
    have h := ex b
    change ¬(radius b _≤gateRadius/2 ∧ denominator b _≤2*P.S) at h
    rw [down] at h
    exact (not_and_or.mp h).imp (fun hn => (lt_of_not_ge hn).le) (fun hn => (lt_of_not_ge hn).le)
  apply (H p h h1 inc).congr
  intro x hx
  obtain ⟨q,eqn,_⟩ := ok x hx
  exact (window_germ u k p (x:=x) (eqn ▸ q.property)).self_of_nhds.symm


end Physical
end Ricci5.Kummer.Concentration
