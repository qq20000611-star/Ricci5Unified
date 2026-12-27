import Ricci5.KummerOrbitTripleMetric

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem wedgeMetric_regular {B : C2 → ChartTriple} {p : C2}
    (reg : ∀ j, ContDiffAt ℝ 3 (fun z => B z j) p) (h : UnitWedge (B p)) (x y : C2) :
    ContDiffAt ℝ 3 (fun z => wedgeMetric (B z) x y) p := by
  have rd (j : Fin 3) (v w : C2) : ContDiffAt ℝ 3 (fun z => B z j ![v,w]) p :=
    (frameRead j v w).contDiff.contDiffAt.comp p (contDiffAt_pi.mpr reg)
  have sl (A : Two) (v w : C2) : twoSlot A v w = A ![v,w] := rfl
  unfold wedgeMetric
  apply ContDiffAt.div
  case hx => exact h.pos.ne'
  all_goals
    simp only [wedgeBracket_eval,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
      simpleTwo_eval,sl]
    repeat' first | apply ContDiffAt.neg | apply ContDiffAt.add | apply ContDiffAt.sub | apply ContDiffAt.mul | exact rd _ _ _

theorem sign_locally_constant {B : C2 → ChartTriple} {p : C2}
    (reg : ∀ j, ContDiffAt ℝ 3 (fun z => B z j) p) (h : UnitWedge (B p)) :
    ∀ᶠ z in 𝓝 p, wedgeSign (B z) = wedgeSign (B p) := by
  have c := (wedgeMetric_regular reg h (1,0) (1,0)).continuousAt
  rcases lt_or_gt_of_ne (h.nonzero (x:=(1,0)) (by simp)) with e|e
  · filter_upwards [c.eventually (gt_mem_nhds e)] with z hz
    exact (ite_eq_right (not_lt_of_ge (le_of_lt hz))).trans (ite_eq_right (not_lt_of_ge e.le)).symm
  · filter_upwards [c.eventually (lt_mem_nhds e)] with z hz
    exact (ite_eq_left hz).trans (ite_eq_left e).symm

theorem tripleMetric_regular {B : C2 → ChartTriple} {p : C2}
    (reg : ∀ j, ContDiffAt ℝ 3 (fun z => B z j) p) (h : UnitWedge (B p)) (x y : C2) :
    ContDiffAt ℝ 3 (fun z => tripleMetric (B z) x y) p := by
  apply (contDiffAt_const (c:=wedgeSign (B p)) |>.mul
    (wedgeMetric_regular reg h x y)).congr_of_eventuallyEq
  filter_upwards [sign_locally_constant reg h] with z hz
  rw [tripleMetric_apply,hz]

variable {M : IndependentMarking} {A : Mat} {a K q D H : ℝ} {u : ℕ → SmoothPotentialTriple}

theorem PointwiseSolution.unit (sol : M.PointwiseSolution A a K q D H u)
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) :
    UnitWedge (M.limitTriple A u F) := unitWedge_of_gram F.index (sol.gram F hf)

theorem PointwiseSolution.metric_change (sol : M.PointwiseSolution A a K q D H u)
    {y : Resolved} (F G : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S)
    (hg : y ∈ G.index.active M.atlas.S) (v w : C2) :
    let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
    tripleMetric (M.limitTriple A u F) v w = tripleMetric (M.limitTriple A u G) (T v) (T w) :=
  (sol.unit F hf).pull (sol.unit G hg) (D:=fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val)
    (sol.natural F G hf hg) v w

theorem UnitWedge.quat_pull {B C : ChartTriple} (h : UnitWedge B) (k : UnitWedge C)
    {T : C2 →L[ℝ] C2} (ha : ∀ i v w, B i ![v,w] = C i ![T v,T w]) (i : Fin 3) (x : C2) :
    T (h.quat i x) = k.quat i (T x) := by
  have inj : Injective T := by
    intro v w e
    by_contra ne
    have p := h.positive (sub_ne_zero.mpr ne)
    rw [h.pull k ha,map_sub,e,sub_self,map_zero] at p
    exact lt_irrefl (0:ℝ) p
  by_contra ne
  have pos := k.positive (sub_ne_zero.mpr ne)
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective (f:=T.toLinearMap)).mp inj
    (T (h.quat i x) - k.quat i (T x))
  change T v = _ at hv
  rw [map_sub (tripleMetric C),LinearMap.sub_apply,←hv,←h.pull k ha,h.fundamental,k.fundamental,
    h.sign_pull k ha,ha,sub_self] at pos
  exact lt_irrefl _ pos

theorem PointwiseSolution.quat_change (sol : M.PointwiseSolution A a K q D H u)
    {y : Resolved} (F G : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S)
    (hg : y ∈ G.index.active M.atlas.S) (i : Fin 3) (v : C2) :
    let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
    T ((sol.unit F hf).quat i v) = (sol.unit G hg).quat i (T v) :=
  (sol.unit F hf).quat_pull (sol.unit G hg) (T:=fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val)
    (sol.natural F G hf hg) i v

def signedForm (B : C2 → ChartTriple) (j : Fin 3) (z : C2) := wedgeSign (B z) • B z j

theorem signedForm_closed {B : C2 → ChartTriple} {p : C2}
    (reg : ∀ j, ContDiffAt ℝ 3 (fun z => B z j) p) (h : UnitWedge (B p))
    (cl : ∀ j, extDeriv (fun z => B z j) p = 0) (j : Fin 3) :
    extDeriv (signedForm B j) p = 0 := by
  have e : signedForm B j =ᶠ[𝓝 p] wedgeSign (B p) • (fun z => B z j) := by
    filter_upwards [sign_locally_constant reg h] with z hz
    rw [signedForm,hz];rfl
  rw [e.extDeriv_eq,extDeriv_smul,cl,smul_zero]

theorem PointwiseSolution.metric_patch (sol : M.PointwiseSolution A a K q D H u)
    (y : Resolved) :
    ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t : ℝ),
      i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧
      closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
      let B := fun z j => M.localTriple A u i o r t j z
      ∀ x ∈ ball (0:C2) (1/2), ∃ h : UnitWedge (B x),
        (∀ v w, ContDiffAt ℝ 3 (fun z => tripleMetric (B z) v w) x) ∧
        (∀ v : C2, v ≠ 0 → 0 < tripleMetric (B x) v v) ∧
        (∀ v w, tripleMetric (B x) v w = tripleMetric (B x) w v) ∧
        (∀ j, extDeriv (signedForm B j) x = 0) ∧
        ∀ j v w, tripleMetric (B x) (h.quat j v) w = signedForm B j x ![v,w] := by
  obtain ⟨i,inst,o,r,t,e,hr,ht,dom,reg,eq⟩ := sol.classical y
  refine ⟨i,inst,o,r,t,e,hr,ht,dom,?_⟩
  intro B x hx
  have h : UnitWedge (B x) := unitWedge_of_gram i (eq x hx).2
  have c (j) : ContDiffAt ℝ 3 (fun z => B z j) x :=
    (reg j).contDiffAt (isOpen_ball.mem_nhds hx)
  exact ⟨h,tripleMetric_regular c h,fun _ hv => h.positive hv,h.symmetric,
    signedForm_closed c h (eq x hx).1,h.fundamental⟩

end Ricci5.Kummer.Forms.IndependentMarking
