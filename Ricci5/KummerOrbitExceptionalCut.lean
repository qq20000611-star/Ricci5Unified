import Ricci5.KummerOrbitExceptionalCommutator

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

theorem finite_cut_bound {P : C2 → WedgeRows} {o : C2} {r R : ℝ}
    (hr : 0 < r) (lt : r < R)
    (hp : ∀ x ∈ closedBall o R, ContDiffAt ℝ 2 P x)
    (hn : ∀ x ∈ closedBall o R, negativeKernel (P x)) :
    ∃ H : ℝ, 0 < H ∧ ∀ (B : C2 → Two), ContDiff ℝ ∞ B →
      (∀ x ∈ closedBall o R, extDeriv B x = 0) →
      ∀ v : C2, ‖v‖ ≤ 1 → ∀ f : C2 → ℝ, Integrable f windowHaar →
      (∀ x, 0 ≤ f x) → (∀ x ∈ closedBall o R, rowCost P B v x ≤ f x) →
        (∫ x in closedBall o r, ‖fderiv ℝ B x v‖^2 ∂windowHaar) ≤
          H * ∫ x, f x ∂windowHaar := by
  let χ : ContDiffBump o := ⟨(r+R)/2,R,by linarith,by linarith⟩
  have hc : ContDiff ℝ ∞ (χ : C2 → ℝ) := χ.contDiff
  have sup : tsupport (χ : C2 → ℝ) ⊆ closedBall o R := χ.tsupport_eq.subset
  have hk := isCompact_closedBall o R
  have ct : ContinuousOn (rowJet P) (closedBall o R) := fun x hx =>
    ((hp x hx).continuousAt.prodMk_nhds
      ((hp x hx).fderiv_right (m:=1) (by norm_num)).continuousAt).mono_left nhdsWithin_le_nhds
  have kn : ∀ z ∈ rowJet P '' closedBall o R, negativeKernel z.1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx
  obtain ⟨ε,C,ep,cp,bd⟩ := compact_cut_symbol (hk.image_of_continuousOn ct) kn hk hc
  refine ⟨C/ε,div_pos cp ep,?_⟩
  intro B hb cl v hv f fi nn cost
  have one (x) (hx : x ∈ closedBall o r) : (χ : C2 → ℝ) =ᶠ[𝓝 x] 1 :=
    χ.eventuallyEq_one_of_mem_ball (closedBall_subset_ball (by change r < (r+R)/2;linarith) hx)
  have a := inner_cut_le windowHaar hk measurableSet_closedBall (closedBall_subset_closedBall lt.le)
    hc sup one (fun _ _ => hb.contDiffAt) cl v
  have symb := bd P (mapsTo_image _ _) v hv
  obtain ⟨sm,inc⟩ := cut_smooth hc sup (B:=B) (fun _ _ => hb.contDiffAt) v
  let A := dOne (cartanCut χ v B)
  have ca : Continuous A := continuous_iff_continuousAt.mpr fun _ =>
    (dOne_smoothAt sm.contDiffAt).continuousAt
  have ia : IntegrableOn (fun x => ‖A x‖^2) (closedBall o R) windowHaar :=
    (ca.norm.pow 2).continuousOn.integrableOn_compact hk
  have ip : IntegrableOn (fun x => formPf (A x)) (closedBall o R) windowHaar :=
    (pf_continuous.comp ca).continuousOn.integrableOn_compact hk
  have le (x) (hx : x ∈ closedBall o R) : ε * ‖A x‖^2 + formPf (A x) ≤ C * f x := by
    refine (symb x hx (A x) (B x)).trans (mul_le_mul_of_nonneg_left (le_trans ?_ (cost x hx)) cp.le)
    unfold localCost A rowCost
    rw [cartanRows ((hp x hx).differentiableAt (by norm_num)) (hc.differentiable (by simp) x)
      (hb.differentiable (by simp) x) (cl x hx),norm_smul,mul_pow,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (by rw [abs_of_nonneg χ.nonneg];exact χ.le_one))) le_rfl
  have h := setIntegral_mono_on ((ia.const_mul ε).add ip) (fi.restrict.const_mul C) hk.measurableSet le
  simp only [Pi.add_apply] at h
  rw [integral_add (ia.const_mul ε) ip,integral_const_mul,integral_const_mul,
    show (∫ x in closedBall o R, formPf (A x) ∂windowHaar) = 0 from cut_pf_zero _ hk sm inc,add_zero] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ ep,mul_comm]
  exact ((mul_le_mul_of_nonneg_left a ep.le).trans h).trans
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral fi (Eventually.of_forall nn)) cp.le)

end Ricci5.Kummer.Forms.IndependentMarking
