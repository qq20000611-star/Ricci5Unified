import Ricci5.KummerAdjointHilbert
import Ricci5.KummerSmoothForcing

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A weak right inverse on one fixed smooth fibre. The one-form is expressed as
a finite sum of L² coefficients times differentials of global smooth functions.
The sign is fixed by integrating d(χ dg) against closed two-forms. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open scoped RealInnerProductSpace
open PeriodChart Matrix

def WeakPaired (M : IndependentMarking) (u : Resolved → Period)
    (S : Finset Probe) (a : ↥S → Lp ℝ 2 flatMeasure) : Prop :=
  ∀ f : RowFunctions, (∀ i, ScalarSmoothOnK3 (f i)) →
    (∀ j : ↥S, Integrable (fun y => a j y * M.rowTest f j.val.val y) flatMeasure) ∧
    rowFunctional u f = -∑ j : ↥S, ∫ y, a j y * M.rowTest f j.val.val y ∂flatMeasure

theorem probe_inner (w : Lp ℝ 2 flatMeasure) (F : C(Resolved,ℝ)) :
    Integrable (fun y => w y * F y) flatMeasure ∧
      ⟪w,ContinuousMap.toLp 2 flatMeasure ℝ F⟫ = ∫ y, w y * F y ∂flatMeasure := by
  let q := ContinuousMap.toLp 2 flatMeasure ℝ F
  have eq : (fun y => ⟪w y,q y⟫) =ᵐ[flatMeasure] fun y => w y * F y := by
    filter_upwards [F.coeFn_toLp (p:=2) (𝕜:=ℝ) flatMeasure] with y hy
    change (ContinuousMap.toLp 2 flatMeasure ℝ F) y = F y at hy
    change q y = F y at hy
    rw [hy,Real.inner_apply,mul_comm]
  exact ⟨(MeasureTheory.L2.integrable_inner (𝕜:=ℝ) w q).congr eq,
    (MeasureTheory.L2.inner_def w q).trans (integral_congr_ae eq)⟩

theorem weak_row_solve (M : IndependentMarking) (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {u : Resolved → Period} (hu : SmoothRows u) (hm : moment u = 0) :
    ∃ (S : Finset Probe) (a : ↥S → Lp ℝ 2 flatMeasure), M.WeakPaired u S a := by
  obtain ⟨S,K,hk,bd⟩ := M.row_functional_bound gap hu hm
  have bound (f : rowClass) : (sourceLinear hu f)^2 ≤ K^2 * ‖M.adjointLinear S f‖^2 := by
    rw [M.adjointLinear_sq]
    exact bd f.val (row_class_smooth f)
  obtain ⟨w,_,hw⟩ := hilbert_lift_functional _ _ hk bound
  refine ⟨S,fun j => -w j,?_⟩
  intro f hf
  let r : rowClass := ⟨f,hf⟩
  refine ⟨fun j => (probe_inner (-w j) (M.probeLinear j.val r)).1,?_⟩
  change sourceLinear hu r = _
  rw [←hw r,PiLp.inner_apply,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h := (probe_inner (-w j) (M.probeLinear j.val r)).2
  rw [inner_neg_left] at h
  exact neg_eq_iff_eq_neg.mp h

theorem weak_balanced_solve (M : IndependentMarking)
    {p : Labels} {s : Tip → Bool} (h : M.Realizes p s)
    (gap : ∀ y, adjointGap (M.wedgeDensity y)) {A : Mat}
    (hn : A * intersection p * Aᵀ = 1) {a : Potentials} (ha : ∀ i, SmoothCovector (a i)) :
    ∀ i, ∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure),
      M.WeakPaired (M.balancedData A a i) S w := by
  intro i
  obtain ⟨hs,hm,_⟩ := M.balanced_projection h hn ha i
  exact M.weak_row_solve gap (contMDiff_pi_space.mp hs) hm

end Ricci5.Kummer.Forms.IndependentMarking
