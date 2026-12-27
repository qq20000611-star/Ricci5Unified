import Ricci5.KummerGlobalCovectorStokes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Stokes for the quadratic term in the cohomology of the perturbed triple. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)

theorem exact_cancellation {a : RealCovector} (ha : SmoothCovector a) :
    ChartCancellation (exactTest a) := by
  intro y F b hb cb sub
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  obtain ⟨χ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,C2)
    F.chart.open_target.isClosed_compl (isClosed_tsupport b)
    (disjoint_left.mpr fun _ hn hx => hn (sub hx)) (n:=∞)
  let c : One C2 ℝ := fun z => χ z • covChart a F.index z
  have sm : ContDiff ℝ ∞ c := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ F.chart.target
    · let p : F.index.domain := ⟨x,F.index.chart_target ▸ hx⟩
      exact χ.contMDiff.contDiff.contDiffAt.smul (ha (F.index.atParam p))
    apply (contDiffAt_const (c:=(0 : C2 →L[ℝ] ℝ))).congr_of_eventuallyEq
    filter_upwards [h0.filter_mono (nhds_le_nhdsSet hx)] with z hz
    simp [c,hz]
  refine Eq.trans (b:=∫ x, formPfCross (dOne b x) (dOne c x) ∂windowHaar) ?_
    (exact_stokes windowHaar hb cb sm).2
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport b
  · have e : covChart a F.index =ᶠ[𝓝 x] c := by
      filter_upwards [h1.filter_mono (nhds_le_nhdsSet hx)] with z hz
      simp [c,hz]
    rw [exactTest,(dOne_germ e).eq_of_nhds]
  rw [zero_dOne (notMem_tsupport_iff_eventuallyEq.mp hx)]
  simp [formPfCross,formPf,pf]

theorem integral_exact_pair (M : IndependentMarking) {a b : RealCovector}
    (ha : SmoothCovector a) (hb : SmoothCovector b) :
    (∫ y, M.testMoment a (exactTest b) y ∂flatMeasure) = 0 :=
  M.integral_testMoment ha (M.exact_regular hb) (exact_cancellation hb)

def exactSquare (M : IndependentMarking) (a : RealCovector) (y : Resolved) :=
  M.testMoment a (exactTest a) y

theorem exactSquare_frame (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) :
    M.exactSquare a y = formPf (dOne (covChart a F.index) F.parameter.val) /
      Complex.normSq F.index.areaCoefficient := by
  rw [exactSquare,M.testMoment_frame ha (M.exact_regular ha) F hf,testCoordinate,exactTest]
  have self (A : Two) : formPfCross A A = 2 * formPf A := by
    simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]
    ring
  rw [self,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem exactSquare_zero_of_nonpos (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    (hn : ∀ y, M.exactSquare a y ≤ 0) : M.exactSquare a = 0 := by
  have cont : Continuous (M.exactSquare a) := M.testMoment_continuous ha (M.exact_regular ha)
  have hi : Integrable (M.exactSquare a) flatMeasure :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : (∫ y, -M.exactSquare a y ∂flatMeasure) = 0 := by
    rw [integral_neg,show (∫ y, M.exactSquare a y ∂flatMeasure) = 0 from M.integral_exact_pair ha ha,neg_zero]
  have ae := (integral_eq_zero_iff_of_nonneg (fun x => neg_nonneg.mpr (hn x)) hi.neg).mp hz
  have z : M.exactSquare a =ᵐ[flatMeasure] 0 := by
    filter_upwards [ae] with x hx
    exact neg_eq_zero.mp hx
  exact Measure.eq_of_ae_eq z cont continuous_const

end Ricci5.Kummer.Forms.IndependentMarking
