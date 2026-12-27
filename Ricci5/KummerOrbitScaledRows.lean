import Ricci5.KummerOrbitDilation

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

def scaledExact (i : ChartIndex) (o : C2) (r t : ℝ) (a : RealCovector) (x : C2) :=
  liftTwo r t (exactTest a i (zoom o r t x))

def scaledRows (M : IndependentMarking) (i : ChartIndex) (o : C2) (r t : ℝ) (x : C2) : WedgeRows :=
  (M.localRows i (zoom o r t x)).comp (liftTwo r⁻¹ t⁻¹)

theorem scaledRows_smooth (M : IndependentMarking) (i : ChartIndex) (o : C2) (r t : ℝ) (x : C2) :
    ContDiffAt ℝ ∞ (M.scaledRows i o r t) x :=
  ((M.localRows_smooth i _).comp x (zoom_smooth o r t).contDiffAt).clm_comp contDiffAt_const

theorem scaledRows_kernel (M : IndependentMarking) (i : ChartIndex) (o : C2)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : C2) :
    negativeKernel (M.scaledRows i o r t x) := by
  intro D hd ne
  have hne : liftTwo r⁻¹ t⁻¹ D ≠ 0 := by
    intro z
    have e := liftTwo_inverse (inv_pos.mpr hr) (inv_pos.mpr ht) D
    rw [z,map_zero] at e
    exact ne e.symm
  rw [←pf_liftTwo (inv_pos.mpr hr) (inv_pos.mpr ht)]
  exact M.localRows_kernel i (zoom o r t x) _ hd hne

theorem scaledExact_regular {a : RealCovector} (ha : SmoothCovector a) {i : ChartIndex}
    {o x : C2} {r t : ℝ} (hx : zoom o r t x ∈ i.domain) :
    ContDiffAt ℝ ∞ (scaledExact i o r t a) x ∧ extDeriv (scaledExact i o r t a) x = 0 := by
  obtain ⟨sm,cl⟩ := exactTest_active ha i hx
  refine ⟨(liftTwo r t).contDiff.contDiffAt.comp x (sm.comp x (zoom_smooth o r t).contDiffAt),?_⟩
  have e := extDeriv_pullback (sm.differentiableAt (by simp)) (zoom_smooth o r t).contDiffAt (by simp)
  simp_rw [zoom_deriv] at e
  change extDeriv ((r*t)⁻¹ • (fun z => (exactTest a i (zoom o r t z)).compContinuousLinearMap
    (stretchMap r t))) x = 0
  rw [extDeriv_smul,e,cl]
  simp;right;ext z;rfl

def zoomDomain (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain]
    (o : C2) (r t : ℝ) := zoom o r t ⁻¹' M.activeChart i

theorem zoomDomain_open (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain]
    (o : C2) (r t : ℝ) : IsOpen (M.zoomDomain i o r t) :=
  (M.activeChart_open i).preimage (zoom_smooth o r t).continuous

theorem SolvesBalanceStep.scaled_eq {M : IndependentMarking} {g : GaugeMetric} {A : Mat}
    {a b : SmoothPotentialTriple} (eq : M.SolvesBalanceStep g A a b)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (j : Fin 3) : EqOn
      (fun x => M.scaledRows i o r t x (scaledExact i o r t (b.val j) x))
      (M.balancedData A a.val j ∘ i.chart.symm ∘ zoom o r t) (M.zoomDomain i o r t) := by
  intro x hx
  simp only [scaledRows,scaledExact,ContinuousLinearMap.comp_apply,liftTwo_inverse hr ht]
  exact eq.chart_rows i j hx

theorem scaled_quadratic (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain]
    (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (a : SmoothPotentialTriple)
    {x : C2} (hx : x ∈ M.zoomDomain i o r t) (j k : Fin 3) :
    M.quadraticRows a.val (i.chart.symm (zoom o r t x)) j k =
      formPfCross (scaledExact i o r t (a.val j) x) (scaledExact i o r t (a.val k) x) /
      (2 * Complex.normSq i.areaCoefficient) := by
  let q := zoom o r t x
  have h : q ∈ M.activeChart i := hx
  let u : i.domain := ⟨q,i.chart_target ▸ h.1⟩
  have y : i.chart.symm q = i.param u := i.chart_symm_param u
  have ha : i.param u ∈ i.active M.atlas.S := y ▸ (show i.chart.symm q ∈ i.active M.atlas.S from h.2)
  unfold scaledExact
  rw [cross_liftTwo hr ht,show i.chart.symm (zoom o r t x) = i.param u from y]
  exact M.quadraticRows_frame a (i.atParam u) ha j k

end Ricci5.Kummer.Forms.IndependentMarking
