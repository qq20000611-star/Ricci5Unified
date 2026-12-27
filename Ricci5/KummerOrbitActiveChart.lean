import Ricci5.KummerOrbitCaccioppoli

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

theorem pf_smooth : ContDiff ℝ ∞ formPf := by
  let _ := two_finite
  let a := rowA.toContinuousLinearMap
  let b := rowB.toContinuousLinearMap
  change ContDiff ℝ ∞ (fun B : Two =>
    a B 0 * b B 0 - a B 1 * b B 1 + a B 2 * b B 2)
  fun_prop

theorem localRows_smooth (M : IndependentMarking) (i : ChartIndex) (x : C2) :
    ContDiffAt ℝ ∞ (M.localRows i) x := by
  let _ := two_finite
  rw [←contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro D
  rw [contDiffWithinAt_univ,contDiffAt_pi]
  intro j
  have hj : ContDiffAt ℝ ∞ (M.markedTest (component j) i) x :=
    ((M.tip (index i)).field_exact (component j) i x).smooth
  exact ((((pf_smooth.contDiffAt.comp x (contDiffAt_const.add hj)).sub contDiffAt_const).sub
    (pf_smooth.contDiffAt.comp x hj))).div_const _

theorem localRows_compact (M : IndependentMarking) (i : ChartIndex) {K : Set C2}
    (hk : IsCompact K) : IsCompact (rowJet (M.localRows i) '' K) := by
  apply hk.image_of_continuousOn
  intro x _
  have h := M.localRows_smooth i x
  exact (h.continuousAt.prodMk
    (h.fderiv_right (m:=∞) (by simp)).continuousAt).continuousWithinAt

def activeChart (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain] :=
  i.chart.target ∩ i.chart.symm ⁻¹' i.active M.atlas.S

theorem activeChart_open (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain] :
    IsOpen (M.activeChart i) :=
  i.chart.isOpen_inter_preimage_symm (i.active_open _)

theorem SolvesBalanceStep.chart_rows {M : IndependentMarking} {g : GaugeMetric} {A : Mat}
    {a b : SmoothPotentialTriple} (eq : M.SolvesBalanceStep g A a b)
    (i : ChartIndex) [Nonempty i.domain] (j : Fin 3) :
    EqOn (fun x => M.localRows i x (exactTest (b.val j) i x))
      (M.balancedData A a.val j ∘ i.chart.symm) (M.activeChart i) := by
  intro x hx
  let u : i.domain := ⟨x,i.chart_target ▸ hx.1⟩
  have y : i.chart.symm x = i.param u := i.chart_symm_param u
  have h : i.param u ∈ i.active M.atlas.S := y ▸ (show i.chart.symm x ∈ i.active M.atlas.S from hx.2)
  rw [Function.comp_apply,y,←(eq j).2]
  funext k
  exact (M.wedgeMoment_frame (b.property j) (e:=component k) rfl (i.atParam u) h).symm

theorem exactTest_active {a : RealCovector} (ha : SmoothCovector a) (i : ChartIndex)
    {x : C2} (hx : x ∈ i.domain) :
    ContDiffAt ℝ ∞ (exactTest a i) x ∧ extDeriv (exactTest a i) x = 0 :=
  ⟨dOne_smoothAt (ha (i.atParam ⟨x,hx⟩)),dOne_closed (ha (i.atParam ⟨x,hx⟩))⟩

theorem local_step_estimate (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain]
    (o : C2) {r R : ℝ} (hr : 0 < r) (lt : r < R) (sub : closedBall o R ⊆ M.activeChart i) :
    ∃ H : ℝ, 0 < H ∧ ∀ (g : GaugeMetric) (A : Mat) (a b : SmoothPotentialTriple),
      M.SolvesBalanceStep g A a b → ∀ j, ∀ v : C2, ‖v‖ ≤ 1 →
      (∫ x in closedBall o r, ‖fderiv ℝ (exactTest (b.val j) i) x v‖^2 ∂windowHaar) ≤
        H * ∫ x in closedBall o R, (‖fderiv ℝ (M.balancedData A a.val j ∘ i.chart.symm) x v‖^2 +
          ‖exactTest (b.val j) i x‖^2) ∂windowHaar := by
  have hc := M.localRows_compact i (isCompact_closedBall o R)
  obtain ⟨H,hH,get⟩ := uniform_caccioppoli hc (by
    rintro _ ⟨x,_,rfl⟩;exact M.localRows_kernel i x) o hr lt
  refine ⟨H,hH,?_⟩
  intro g A a b eq j v hv
  have h (x) (hx : x ∈ closedBall o R) :=
    exactTest_active (b.property j) i (x:=x) (i.chart_target ▸ (sub hx).1)
  refine (get (M.localRows i) (mapsTo_image _ _) (fun x _ => M.localRows_smooth i x)
    _ (fun x hx => (h x hx).1) (fun x hx => (h x hx).2) v hv windowHaar inferInstance).trans_eq ?_
  congr 1
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x hx
  have e := (eq.chart_rows i j).eventuallyEq_of_mem ((M.activeChart_open i).mem_nhds (sub hx))
  simp only [rowCost,e.fderiv_eq]

end Ricci5.Kummer.Forms.IndependentMarking
