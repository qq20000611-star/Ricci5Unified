import Ricci5.KummerOrbitCartan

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
def rowCost (P : C2 → WedgeRows) (B : C2 → Two) (v x : C2) :=
  ‖fderiv ℝ (fun y => P y (B y)) x v‖^2 + ‖B x‖^2

theorem cut_pf_zero (μ : Measure C2) [μ.IsAddHaarMeasure] {K : Set C2}
    (hk : IsCompact K) {a : One C2 ℝ} (ha : ContDiff ℝ ∞ a)
    (supp : tsupport a ⊆ K) :
    (∫ x in K, formPf (dOne a x) ∂μ) = 0 := by
  have out : ∀ x ∈ Kᶜ, formPf (dOne a x) = 0 := by
    intro x hx
    have g : a =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hx (supp h)
    have z : dOne a x = 0 := by
      rw [(dOne_germ g).self_of_nhds]
      ext t
      have ht : t = ![t 0,t 1] := by funext j;fin_cases j <;> rfl
      change dOne (fun _ : C2 => (0:Cot)) x t = _
      rw [ht,dOne_apply (differentiableAt_const _)]
      simp
    simp [z,formPf,pf]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero out]
  have h := (exact_stokes μ ha (hk.of_isClosed_subset (isClosed_tsupport _) supp) ha).2
  have eq (A : Two) : formPfCross A A = 2 * formPf A := by
    simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply];ring
  simp_rw [eq] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem cut_smooth {K : Set C2} {χ : C2 → ℝ} {B : C2 → Two}
    (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ K)
    (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) (v : C2) :
    ContDiff ℝ ∞ (cartanCut χ v B) ∧ tsupport (cartanCut χ v B) ⊆ K := by
  have inc : tsupport (cartanCut χ v B) ⊆ K :=
    (tsupport_smul_subset_left (f:=χ) (g:=fun x => insertDir v (B x))).trans sup
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,inc⟩
  intro x
  by_cases h : x ∈ K
  · exact hc.contDiffAt.smul ((insertDir v).contDiff.contDiffAt.comp x (hb x h))
  exact (contDiffAt_const (c:=(0:Cot))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp fun hx => h (inc hx))

theorem cut_integral_estimate (μ : Measure C2) [μ.IsAddHaarMeasure]
    {K : Set C2} (hk : IsCompact K) {P : C2 → WedgeRows} {χ : C2 → ℝ}
    (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ K) (one : ∀ x, |χ x| ≤ 1)
    (hp : ∀ x ∈ K, ContDiffAt ℝ ∞ P x)
    {v : C2} {ε C : ℝ} (cp : 0 < C)
    (symb : ∀ x ∈ K, ∀ D Y, ε * ‖D‖^2 + formPf D ≤
      C * localCost (P x) (cartanError P χ v x) D Y)
    {B : C2 → Two} (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) (cl : ∀ x ∈ K, extDeriv B x = 0) :
    ε * (∫ x in K, ‖dOne (cartanCut χ v B) x‖^2 ∂μ) ≤
      C * ∫ x in K, rowCost P B v x ∂μ := by
  obtain ⟨sm,inc⟩ := cut_smooth hc sup hb v
  let A := dOne (cartanCut χ v B)
  have ca : Continuous A := continuous_iff_continuousAt.mpr fun _ =>
    (dOne_smoothAt sm.contDiffAt).continuousAt
  have ia : IntegrableOn (fun x => ‖A x‖^2) K μ := (ca.norm.pow 2).continuousOn.integrableOn_compact (μ:=μ) hk
  have ip : IntegrableOn (fun x => formPf (A x)) K μ := (pf_continuous.comp ca).continuousOn.integrableOn_compact (μ:=μ) hk
  have cr : ContinuousOn (rowCost P B v) K := by
    intro x hx
    have t := ((hp x hx).clm_apply (hb x hx)).fderiv_right (m:=∞) (by simp)
    exact (((t.continuousAt.clm_apply (continuousAt_const (y:=v))).norm.pow 2).add
      ((hb x hx).continuousAt.norm.pow 2)).continuousWithinAt
  have ir := cr.integrableOn_compact (μ:=μ) hk
  have bd (x) (hx : x ∈ K) : ε * ‖A x‖^2 + formPf (A x) ≤ C * rowCost P B v x := by
    refine (symb x hx (A x) (B x)).trans (mul_le_mul_of_nonneg_left ?_ cp.le)
    unfold localCost A rowCost
    rw [cartanRows ((hp x hx).differentiableAt (by simp)) (hc.differentiable (by simp) x)
      ((hb x hx).differentiableAt (by simp)) (cl x hx),norm_smul,mul_pow,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (one x))) le_rfl
  have h := setIntegral_mono_on ((ia.const_mul ε).add ip) (ir.const_mul C) hk.measurableSet bd
  simp only [Pi.add_apply] at h
  rw [integral_add (ia.const_mul ε) ip,integral_const_mul,integral_const_mul,
    show (∫ x in K, formPf (A x) ∂μ) = 0 from cut_pf_zero μ hk sm inc,add_zero] at h
  exact h

end Ricci5.Kummer.Forms.IndependentMarking
