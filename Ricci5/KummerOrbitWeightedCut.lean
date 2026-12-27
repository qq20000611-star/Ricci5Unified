import Ricci5.KummerOrbitScaledCoercive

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

theorem compact_operator_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (C2 × C2)} (hk : IsCompact K)
    (F : C2 × C2 → E →L[ℝ] E) (hf : Continuous F) :
    ∃ d : ℝ, ∀ z ∈ K, ∀ B, ‖F z B‖ ≤ d * ‖B‖ := by
  obtain ⟨d,bd⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨d,fun z hz B => ((F z).le_opNorm B).trans
    (mul_le_mul_of_nonneg_right (bd z hz) (norm_nonneg _))⟩

theorem cost_of_cut {K : Set C2} (hk : IsCompact K)
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ K, ∀ v : C2, ‖v‖ ≤ 1 → ∀ B : Two,
    ‖wedgeBy (fderiv ℝ χ x) (insertDir v B)‖^2 ≤ D * ‖B‖^2 := by
  let F (z : C2 × C2) := (wedgeBy (fderiv ℝ χ z.1)).comp (insertDir z.2)
  have h : Continuous F := (wedgeBy.continuous.comp
    ((hc.fderiv_right (m:=∞) (by simp)).continuous.comp continuous_fst)).clm_comp
      (insertDir_cont.comp continuous_snd)
  obtain ⟨d,bd⟩ := compact_operator_bound (hk.prod (isCompact_closedBall (0:C2) 1)) F h
  refine ⟨d^2,sq_nonneg _,?_⟩
  intro x hx v hv B
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (bd (x,v) ⟨hx,mem_closedBall_zero_iff.mpr hv⟩ B) 2

def dCost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : C2 → ℝ) (v : C2) (f : C2 → E) (x : C2) := (χ x)^2 * ‖fderiv ℝ f x v‖^2

theorem dCost_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) (v : C2) {f : C2 → E} {x : C2}
    (hf : ContDiffAt ℝ ∞ f x) : ContinuousAt (dCost χ v f) x :=
  (hc.continuous.continuousAt.pow 2).mul
    (((hf.fderiv_right (m:=∞) (by simp)).continuousAt.clm_apply continuousAt_const).norm.pow 2)

theorem weighted_cut_point {P : C2 → WedgeRows} {χ : C2 → ℝ} {B : C2 → Two}
    {x v : C2} (hc : DifferentiableAt ℝ χ x) (hp : DifferentiableAt ℝ P x)
    (hb : DifferentiableAt ℝ B x) (cl : extDeriv B x = 0) {ε C D : ℝ} (ep : 0 < ε)
    (dp : 0 ≤ D) (cost : ∀ Y, ‖wedgeBy (fderiv ℝ χ x) (insertDir v Y)‖^2 ≤ D * ‖Y‖^2)
    (symb : ∀ Z Y, ε * ‖Z‖^2 + formPf Z ≤ C * localCost (P x) (cartanError P χ v x) Z Y) :
    ε/2 * dCost χ v B x + formPf (dOne (cartanCut χ v B) x) ≤
      (C+ε*D) * (dCost χ v (fun z => P z (B z)) x + ‖B x‖^2) := by
  let Z := dOne (cartanCut χ v B) x
  let E := wedgeBy (fderiv ℝ χ x) (insertDir v (B x))
  have e : Z - E = χ x • fderiv ℝ B x v := by
    unfold Z E
    rw [cartanCut_deriv hc hb cl,add_sub_cancel_right]
  have l : dCost χ v B x ≤ 2*‖Z‖^2 + 2*D*‖B x‖^2 := by
    have u := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le Z E) 2
    rw [e,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at u
    have h : ‖E‖^2 ≤ D * ‖B x‖^2 := cost _
    unfold dCost
    nlinarith only [u,h,sq_nonneg (‖Z‖ - ‖E‖)]
  have b := symb Z (B x)
  have id : localCost (P x) (cartanError P χ v x) Z (B x) =
      dCost χ v (fun z => P z (B z)) x + ‖B x‖^2 := by
    unfold localCost Z dCost
    rw [cartanRows hp hc hb cl,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [id] at b
  have nn : 0 ≤ dCost χ v (fun z => P z (B z)) x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  change ε/2 * _ + formPf Z ≤ _
  linarith only [b,mul_le_mul_of_nonneg_left l ep.le,mul_nonneg (mul_nonneg ep.le dp) nn]

theorem weighted_caccioppoli {L : Set RowJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, negativeKernel z.1) {K : Set C2} (hk : IsCompact K)
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ K) :
    ∃ H : ℝ, 0 < H ∧ ∀ (P : C2 → WedgeRows), MapsTo (rowJet P) K L →
      (∀ x ∈ K, ContDiffAt ℝ ∞ P x) → ∀ (B : C2 → Two),
      (∀ x ∈ K, ContDiffAt ℝ ∞ B x) → (∀ x ∈ K, extDeriv B x = 0) →
      ∀ v : C2, ‖v‖ ≤ 1 →
        (∫ x in K, dCost χ v B x ∂windowHaar) ≤ H *
          ∫ x in K, (dCost χ v (fun z => P z (B z)) x + ‖B x‖^2) ∂windowHaar := by
  obtain ⟨ε,C,ep,cp,bd⟩ := compact_cut_symbol hl kn hk hc
  obtain ⟨D,dp,cost⟩ := cost_of_cut hk hc
  refine ⟨(C+ε*D)/(ε/2),by positivity,?_⟩
  intro P incl hp B hb cl v hv
  obtain ⟨sm,inc⟩ := cut_smooth hc sup hb v
  let A := dOne (cartanCut χ v B)
  have ca : Continuous A := continuous_iff_continuousAt.mpr fun _ =>
    (dOne_smoothAt sm.contDiffAt).continuousAt
  have ip : IntegrableOn (fun x => formPf (A x)) K windowHaar :=
    (pf_continuous.comp ca).continuousOn.integrableOn_compact hk
  have li : ContinuousOn (dCost χ v B) K :=
    fun x hx => (dCost_cont hc v (hb x hx)).continuousWithinAt
  have il := li.integrableOn_compact (μ:=windowHaar) hk
  have cri : ContinuousOn (fun x => dCost χ v (fun z => P z (B z)) x + ‖B x‖^2) K :=
    fun x hx => ((dCost_cont hc v
      ((hp x hx).clm_apply (hb x hx))).add ((hb x hx).continuousAt.norm.pow 2)).continuousWithinAt
  have ir := cri.integrableOn_compact (μ:=windowHaar) hk
  have h := setIntegral_mono_on ((il.const_mul (ε/2)).add ip) (ir.const_mul (C+ε*D))
    hk.measurableSet (fun x hx => weighted_cut_point (hc.differentiable (by simp) x)
      ((hp x hx).differentiableAt (by simp)) ((hb x hx).differentiableAt (by simp))
      (cl x hx) ep dp (cost x hx v hv) (bd P incl v hv x hx))
  simp only [Pi.add_apply] at h
  rw [integral_add (il.const_mul _) ip,integral_const_mul,integral_const_mul,
    show (∫ x in K, formPf (A x) ∂windowHaar) = 0 from cut_pf_zero windowHaar hk sm inc,add_zero] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos ep),mul_comm]
  exact h

end Ricci5.Kummer.Forms.IndependentMarking
