import Ricci5.KummerOrbitB1Periods

variable [flatShapeData : Ricci5.Kummer.FlatShape]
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

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instB1SliceTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {c C ε : ℝ} {a : ModeConstants c C}
    {P : BackgroundScale} {R : ℝ} {p : Labels} {s : Labels → ModeSlice P R}

theorem ModeSlice.closed_model (t : ModeSlice P R) (j : Fin 3) :
    t.M.ClosedProbe (t.M.markedTest (component j)) := by
  refine ⟨t.M.marked_regular (e:=component j) rfl,?_⟩
  intro y F
  exact congrFun (t.M.smooth_closed (component j) F.index).2 F.parameter.val

theorem ModeSlice.flat_model (t v : ModeSlice P R) (j : Fin 3) (w u : Torus) (x y : C2) :
    t.M.markedTest (component j) (.window w) x =
      v.M.markedTest (component j) (.window u) y :=
  flat_marked _ _ _ _ _ _ _

theorem GluingChart.metric_realized (i : GluingChart a ε) {u} (hu : u ∈ a.ball)
    {y} (hy : y ∈ i.z.site.region) (hx : i.z.site.coord y ∈ ball (0:C2) (1/4)) (j k : Fin 4) :
    let t := i.s u
    metricEntries (i.frame u (i.z.site.coord y)) j k =
      t.M.limitMetric t.A t.seq y (i.z.site.basis hy (oriented j)) (i.z.site.basis hy (oriented k)) := by
  have m := unitRegion_unit (i.frame_region hu hx)
  rw [metricEntries,m.canonical_eq]
  exact (ModeSite.metric (i.ctrl.active u hu) (i.s u).sol hy m _ _).symm

theorem GluingChart.joint (i : GluingChart a ε) {u} (hu : u ∈ a.ball)
    {x : C2} (hx : x ∈ ball (0:C2) (1/4)) :
    ContDiffAt ℝ ∞ (uncurry i.frame) (u,x) ∧
    ContDiffAt ℝ ∞ (metricEntries ∘ uncurry i.frame) (u,x) ∧
    ContDiffAt ℝ ∞ (uncurry i.raw) (u,x) ∧ ModeJoint i.s a.ball i.z.site := by
  have m := unitRegion_unit (i.frame_region hu hx)
  have f := i.frame_regular hu (modeDisk_sub (ball_subset_closedBall hx))
  exact ⟨f,m.definite.entries_smooth.comp (u,x) f,i.raw_regular hu x,i.ctrl.reg⟩

def prescribedGram (a : ℝ) (p u : Labels) (i l : ModeIndex) :=
  (if i = l then 1 else 0) + gramPolynomial i l (relativePeriod a p u)

theorem GluingFamily.modes (h : GluingFamily a ε p s) {u} (hu : u ∈ a.ball) :
    let t := s u
    t.M.PeriodModes t.A t.seq t.F t.Q (relativePeriod (R^8) p u) :=
  (h.period u hu).2.2.2.2.1

theorem GluingFamily.gram (h : GluingFamily a ε p s) :
    RealizesGram (R^8) p a.d (prescribedGram (R^8) p) := by
  intro u hu
  have m := h.modes hu
  exact ⟨_,_,_,_,_,_,_,(s u).data,m,funext fun i => funext fun l => (m.entries i l).symm⟩

theorem GluingFamily.actual_gram (h : GluingFamily a ε p s) {u} (hu : u ∈ a.ball)
    (E : TangentBases) (he : (s u).orthonormal E) :
    let t := s u
    t.M.tensorGram t.A t.seq t.Q E = prescribedGram (R^8) p u := by
  have m := h.modes hu
  exact ((s u).data.tensorGram_eq m.toModeIntegrals E he).trans
    (funext fun i => funext fun l => m.entries i l)

theorem GluingFamily.period_gram (h : GluingFamily a ε p s) {u} (hu : u ∈ a.ball)
    {E : Labels → TangentBases} (he : ∀ v ∈ a.ball, (s v).orthonormal (E v)) :
    (fun v => let t := s v; t.M.tensorGram t.A t.seq t.Q (E v)) =ᶠ[𝓝 u]
      prescribedGram (R^8) p := by
  filter_upwards [isOpen_ball.mem_nhds hu] with v hv
  exact h.actual_gram hv _ (he v hv)

theorem gram_rate (a : ModeConstants c C) (ε : ℝ) (hC : 0 < C) :
    ∃ L : ℕ → ℝ, (∀ n, 0 ≤ L n) ∧
    ∀ {P : BackgroundScale} {R : ℝ} {p : Labels} {s : Labels → ModeSlice P R},
    GluingFamily a ε p s → ∀ u ∈ a.ball, ∀ n i l,
      ‖iteratedFDeriv ℝ n (fun v => prescribedGram (R^8) p v i l -
        (if i = l then 1 else 0)) u‖ ≤ L n * (R^8)^4 := by
  choose L lp bd using uniform_trace_jets hC a.d
  refine ⟨L,lp,?_⟩
  intro P R p s h u hu n
  exact bd n _ p (fun b => (h.central b).2) _ h.gram u hu

end Ricci5.Kummer.Forms.IndependentMarking
