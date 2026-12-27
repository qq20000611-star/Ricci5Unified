import Ricci5.KummerOrbitExceptionalTransfer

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
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}

variable {p : Labels} {s : Tip → Bool} {i : ChartIndex} [Nonempty i.domain]
  {o : C2} {r t : ℝ} {S : Set C2} {g : GaugeMetric} {b : Tip} {X : Resolved → Two}

theorem WeakRepresentative.zoom_approximation (rep : M.WeakRepresentative A u g b X)
    (h : M.Realizes p s) (det : M.densityClose) (hr : 0 < r) (ht : 0 < t)
    (hk : IsCompact S) (dom : S ⊆ M.zoomDomain i o r t)
    {U L : C2 → Two} (reg : ∀ x ∈ S, Mode.ClosedTwoAt U x)
    (eq : ∀ᵐ x ∂windowHaar.restrict S, L x = U x + M.zoomField i o r t X x) :
    ∃ W, DominatedPatch S W L := by
  obtain ⟨w,B,bp,step,cv⟩ := rep.approximation
  have hw (n) : SmoothCovector (w n) := (step n).1
  let W (n : ℕ) := U + scaledExact i o r t (w n)
  have active {x} (hx : x ∈ S) : zoom o r t x ∈ i.domain := i.chart_target ▸ (dom hx).1
  have cw (n) (x) (hx : x ∈ S) : Mode.ClosedTwoAt (W n) x := by
    obtain ⟨sm,cl⟩ := scaledExact_regular (hw n) (active hx)
    exact (reg x hx).add ⟨sm.of_le (by simp),cl⟩
  obtain ⟨C,cp,cost⟩ := scaledExact_control h det hr ht hk dom
  have bd (n : ℕ) : (∫ x in S, ‖W (n+1) x - W n x‖^2 ∂windowHaar) ≤
      (1/64)^n * (C*(40*B)) := by
    have e : (∫ x in S, ‖W (n+1) x - W n x‖^2 ∂windowHaar) =
        ∫ x in S, ‖scaledExact i o r t (w (n+1)-w n) x‖^2 ∂windowHaar := by
      apply setIntegral_congr_fun hk.measurableSet
      intro x hx
      simp only [W,Pi.add_apply,add_sub_add_left_eq_sub,
        scaledExact_sub (hw (n+1)) (hw n) (active hx)]
    rw [e,mul_left_comm _ C]
    exact (cost _ (smoothCovector_sub (hw (n+1)) (hw n))).trans
      (mul_le_mul_of_nonneg_left ((step n).2.2.2 1) cp.le)
  have major := dominated_of_gap hk cw bd
  refine ⟨W,cw,?_,major.majorant⟩
  filter_upwards [eq,ae_restrict_mem hk.measurableSet,ae_restrict_of_ae (zoom_ae cv i o hr ht)]
    with x ex hx tx
  have t := ((M.zoomPull i o r t x).continuous.tendsto _).comp (tx (dom hx).1)
  rw [ex]
  apply ((tendsto_const_nhds (x:=U x)).add t).congr
  intro n
  exact congrArg (U x + ·) (zoomField_test (dom hx) (M.exact_regular (hw n)))

def WeakPatch (S : Set C2) (W : C2 → Two) : Prop :=
  MemLp W 2 (windowHaar.restrict S) ∧ DistributionClosed S W

theorem WeakRepresentative.local_closed (rep : M.WeakRepresentative A u g b X)
    (h : M.Realizes p s) (det : M.densityClose) (hr : 0 < r) (ht : 0 < t)
    (hk : IsCompact S) (dom : S ⊆ M.zoomDomain i o r t) :
    WeakPatch S (M.zoomField i o r t (M.representativeField b X)) := by
  obtain ⟨W,hw⟩ := rep.zoom_approximation h det hr ht hk dom
    (U:=zoomTest (M.exceptionalSeed b) i o r t)
    (L:=M.zoomField i o r t (M.representativeField b X))
    (fun x _ => M.exceptional_zoom_closed b i o r t x) (by
      filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
      rw [←zoomField_test (dom hx) (M.exceptional_regular b)]
      simp only [representativeField,zoomField,Pi.add_apply,map_add])
  exact ⟨hw.mem hk,hw.closed hk⟩

theorem WeakRepresentative.local_projected (rep : M.WeakRepresentative A u g b X)
    (sol : M.PointwiseSolution A a K q D H u)
    (h : M.Realizes p s) (det : M.densityClose) (hr : 0 < r) (ht : 0 < t)
    (hk : IsCompact S) (dom : S ⊆ M.zoomDomain i o r t)
    (cl : ∀ x ∈ S, ∀ j, Mode.ClosedTwoAt (M.localTriple A u i o r t j) x) :
    WeakPatch S (M.zoomField i o r t (M.projectedField A u b X)) := by
  let R := fun x j => M.localTriple A u i o r t j x
  let U := zoomTest (M.exceptionalSeed b) i o r t -
    (fun x => tripleMap (R x) (M.seedMoment A u b))
  have reg (x) (hx : x ∈ S) : Mode.ClosedTwoAt U x :=
    (M.exceptional_zoom_closed b i o r t x).sub
      (Mode.closed_combination (B:=R) (cl x hx) (M.seedMoment A u b))
  obtain ⟨W,hw⟩ := rep.zoom_approximation h det hr ht hk dom reg
    (L:=M.zoomField i o r t (M.projectedField A u b X)) (by
      filter_upwards [ae_restrict_mem hk.measurableSet,
        ae_restrict_of_ae (zoom_ae (rep.coordinates sol) i o hr ht)] with x hx tx
      rw [sol.zoom_projected hr ht (dom hx),normalPart,sol.zoom_coordinates hr ht (dom hx),
        tx (dom hx).1]
      simp only [U,Pi.sub_apply,←zoomField_test (dom hx) (M.exceptional_regular b),R]
      simp only [representativeField,zoomField,Pi.add_apply,map_add]
      abel)
  exact ⟨hw.mem hk,hw.closed hk⟩

end Ricci5.Kummer.Forms.IndependentMarking
