import Ricci5.KummerFirstOrderCommutator

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Apply a translated and reflected kernel as a test in each weak row.
The sign is fixed by the derivative of y ↦ x - y. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open scoped Convolution
open ContinuousLinearMap MeasureTheory.Measure

def mollifiedVector (w : ChartVector) (κ : C2 → ℝ) : ChartVector :=
  fun j => chartMollify (w j) κ

theorem reflected_kernel_deriv {κ : C2 → ℝ} (hs : ContDiff ℝ ∞ κ) (x y v : C2) :
    fderiv ℝ (fun t => κ (x-t)) y v = -jetKernelDir κ v (x-y) := by
  let T : C2 → C2 := fun z => x-z
  have d : DifferentiableAt ℝ T y := by unfold T; fun_prop
  have e : fderiv ℝ T y = -ContinuousLinearMap.id ℝ C2 := by
    change fderiv ℝ (fun z => x-id z) y = _
    rw [fderiv_const_sub,fderiv_id]
  change fderiv ℝ (κ ∘ T) y v = _
  rw [fderiv_comp y (hs.differentiable (by simp) _) d,e]
  simp [jetKernelDir,T]

theorem CompactMatrixSystem.smooth_entry {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K) (k : Fin 4) (d : JetIndex) :
    ContDiff ℝ ∞ (fun x => A x k d) := contDiff_pi.mp (contDiff_pi.mp h.smooth k) d

theorem CompactMatrixSystem.reflected_equation {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K)
    {κ : C2 → ℝ} (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (k : Fin 4) (x : C2) :
    (∑ d : JetIndex, chartMollify (fun y => A y k d * w d.2 y)
      (jetKernelDir κ (tangentBasis d.1)) x) = -chartMollify (q k) κ x := by
  let φ : C2 → ℝ := fun y => κ (x-y)
  have sp : ContDiff ℝ ∞ φ := hs.comp (contDiff_const.sub contDiff_id)
  have cp : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have eq := (h.weak.2 k φ sp cp (subset_univ _)).2
  let G (d : JetIndex) (y : C2) :=
    (A y k d * w d.2 y) * jetKernelDir κ (tangentBasis d.1) (x-y)
  have hi (d : JetIndex) : Integrable (G d) windowHaar := by
    have iw := (h.unknown d.2).1.locallyIntegrable (by norm_num)
    exact chartMollify_int (iw.continuous_mul (h.smooth_entry k d).continuous)
      ((hs.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _) x
  have et : matrixTest A w φ k = fun y => -∑ d, G d y := by
    funext y
    unfold matrixTest jetAction
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [pureJet,valueAt,φ,reflected_kernel_deriv hs,G]
    ring
  have er : (fun y => φ y * q k y) = fun y => q k y * κ (x-y) := funext fun y => mul_comm _ _
  rw [et,integral_neg,integral_finsetSum _ (fun d _ => hi d),er] at eq
  exact neg_eq_iff_eq_neg.mp eq.2

theorem CompactMatrixSystem.mollified_divergence {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K)
    {κ : C2 → ℝ} (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (k : Fin 4) (x : C2) :
    divergenceRows A (mollifiedVector w κ) x k =
      (∑ d : JetIndex, jetCommutator (fun y => A y k d) (w d.2) κ (tangentBasis d.1) x)
        - chartMollify (q k) κ x := by
  simp only [jetCommutator,Finset.sum_sub_distrib,h.reflected_equation hs hc k x,
    sub_neg_eq_add,add_sub_cancel_right]
  rfl

end Ricci5.Kummer.Forms.IndependentMarking
