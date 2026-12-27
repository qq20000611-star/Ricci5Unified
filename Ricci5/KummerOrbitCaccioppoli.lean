import Ricci5.KummerOrbitCutEstimate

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



open Metric
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
set_option synthInstance.maxSize 8192

theorem insertDir_cont : Continuous insertDir := by
  let _ := two_finite
  apply continuous_clm_apply.mpr
  intro B
  apply continuous_clm_apply.mpr
  intro v
  simp only [insertDir_apply]
  exact B.toContinuousMultilinearMap.cont.comp (show Continuous (fun x => ![x,v]) from
    continuous_pi fun i => by fin_cases i <;> simp <;> constructor <;> fun_prop)

abbrev RowJetData := WedgeRows × (C2 →L[ℝ] WedgeRows)
def rowJet (P : C2 → WedgeRows) (x : C2) : RowJetData := (P x, fderiv ℝ P x)

/-- All coefficients, points on the support, and directions of length at
most one are covered by a single pair of constants. -/
theorem compact_cut_symbol {L : Set RowJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, negativeKernel z.1) {K : Set C2} (hk : IsCompact K)
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (P : C2 → WedgeRows), MapsTo (rowJet P) K L →
      ∀ v : C2, ‖v‖ ≤ 1 → ∀ x ∈ K, ∀ D Y,
        ε * ‖D‖^2 + formPf D ≤ C * localCost (P x) (cartanError P χ v x) D Y := by
  let V := closedBall (0:C2) 1
  let T := L ×ˢ K ×ˢ V
  have ct : IsCompact T := hl.prod (hk.prod (isCompact_closedBall _ _))
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp ct
  let A (z : T) := z.val.1.1
  let Q (z : T) := (A z).comp
    ((wedgeBy (fderiv ℝ χ z.val.2.1)).comp (insertDir z.val.2.2)) -
      χ z.val.2.1 • z.val.1.2 z.val.2.2
  have ca : Continuous A := continuous_subtype_val.fst.fst
  have cq : Continuous Q := by
    have cx := (continuous_subtype_val (p:=fun x => x ∈ T)).snd.fst
    have cv := (continuous_subtype_val (p:=fun x => x ∈ T)).snd.snd
    have dc := (hc.fderiv_right (m:=∞) (by simp)).continuous
    exact (ca.clm_comp ((wedgeBy.continuous.comp (dc.comp cx)).clm_comp
      (insertDir_cont.comp cv))).sub ((hc.continuous.comp cx).smul
      (continuous_subtype_val.fst.snd.clm_apply cv))
  obtain ⟨ε,C,ep,cp,bd⟩ := uniform_local_symbol A Q ca cq fun z => kn _ z.property.1
  refine ⟨ε,C,ep,cp,?_⟩
  intro P hp v hv x hx D Y
  exact bd ⟨(rowJet P x,x,v),hp hx,hx,mem_closedBall_zero_iff.mpr hv⟩ D Y

theorem inner_cut_le (μ : Measure C2) [μ.IsAddHaarMeasure]
    {K U : Set C2} (hk : IsCompact K) (um : MeasurableSet U) (sub : U ⊆ K)
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ K)
    (one : ∀ x ∈ U, χ =ᶠ[𝓝 x] 1)
    {B : C2 → Two} (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) (cl : ∀ x ∈ K, extDeriv B x = 0)
    (v : C2) :
    (∫ x in U, ‖fderiv ℝ B x v‖^2 ∂μ) ≤ ∫ x in K, ‖dOne (cartanCut χ v B) x‖^2 ∂μ := by
  have sm := (cut_smooth hc sup hb v).1
  have ca : Continuous (dOne (cartanCut χ v B)) :=
    continuous_iff_continuousAt.mpr fun _ => (dOne_smoothAt sm.contDiffAt).continuousAt
  have hi : IntegrableOn (fun x => ‖dOne (cartanCut χ v B) x‖^2) K μ :=
    (ca.norm.pow 2).continuousOn.integrableOn_compact hk
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set hi
    (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall sub))
  apply setIntegral_congr_fun um
  intro x hx
  have e : fderiv ℝ χ x = 0 := by
    rw [(one x hx).fderiv_eq]
    exact fderiv_const_apply (𝕜:=ℝ) (1:ℝ)
  change ‖fderiv ℝ B x v‖^2 = ‖dOne (cartanCut χ v B) x‖^2
  rw [cartanCut_deriv (hc.differentiable (by simp) x)
    ((hb x (sub hx)).differentiableAt (by simp)) (cl x (sub hx)),e,(one x hx).self_of_nhds]
  simp

theorem uniform_caccioppoli {L : Set RowJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, negativeKernel z.1) (o : C2) {r R : ℝ} (hr : 0 < r) (lt : r < R) :
    ∃ H : ℝ, 0 < H ∧ ∀ (P : C2 → WedgeRows), MapsTo (rowJet P) (closedBall o R) L →
      (∀ x ∈ closedBall o R, ContDiffAt ℝ ∞ P x) →
      ∀ (B : C2 → Two), (∀ x ∈ closedBall o R, ContDiffAt ℝ ∞ B x) →
      (∀ x ∈ closedBall o R, extDeriv B x = 0) →
      ∀ v : C2, ‖v‖ ≤ 1 → ∀ μ : Measure C2, μ.IsAddHaarMeasure →
        (∫ x in closedBall o r, ‖fderiv ℝ B x v‖^2 ∂μ) ≤
          H * ∫ x in closedBall o R, rowCost P B v x ∂μ := by
  let χ : ContDiffBump o := ⟨(r+R)/2,R,by linarith,by linarith⟩
  have hc : ContDiff ℝ ∞ (χ : C2 → ℝ) := χ.contDiff
  have sup : tsupport (χ : C2 → ℝ) ⊆ closedBall o R := χ.tsupport_eq.subset
  have hk := isCompact_closedBall o R
  obtain ⟨ε,C,ep,cp,bd⟩ := compact_cut_symbol hl kn hk hc
  refine ⟨C/ε,div_pos cp ep,?_⟩
  intro P incl hp B hb cl v hv μ hm
  have one (x) (hx : x ∈ closedBall o r) : (χ : C2 → ℝ) =ᶠ[𝓝 x] 1 :=
    χ.eventuallyEq_one_of_mem_ball (closedBall_subset_ball (by change r < (r+R)/2;linarith) hx)
  have a := inner_cut_le μ hk measurableSet_closedBall (closedBall_subset_closedBall lt.le)
    hc sup one hb cl v
  have b := cut_integral_estimate μ hk hc sup (fun x => by
    rw [abs_of_nonneg χ.nonneg];exact χ.le_one) hp cp (bd P incl v hv) hb cl
  rw [div_mul_eq_mul_div,le_div_iff₀ ep,mul_comm]
  exact (mul_le_mul_of_nonneg_left a ep.le).trans b

end Ricci5.Kummer.Forms.IndependentMarking
