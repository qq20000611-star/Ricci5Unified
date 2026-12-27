import Ricci5.KummerOrbitCoupledSymbol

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
open Metric


set_option synthInstance.maxHeartbeats 160000
local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def tripleCost (P : C2 → CoupledRows) (B : C2 → ChartTriple) (v x : C2) :=
  ‖fderiv ℝ (fun z => P z (B z)) x v‖^2 + ‖B x‖^2

theorem coupled_caccioppoli {L : Set TripleJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, coupledNegative z.1) (o : C2) {r R : ℝ} (hr : 0 < r) (lt : r < R) :
    ∃ H : ℝ, 0 < H ∧ ∀ (P : C2 → CoupledRows), MapsTo (tripleJet P) (closedBall o R) L →
      (∀ x ∈ closedBall o R, DifferentiableAt ℝ P x) →
      ∀ (B : C2 → ChartTriple), ContDiff ℝ ∞ B →
      (∀ x ∈ closedBall o R, ∀ i, extDeriv (fun z => B z i) x = 0) →
      ∀ v : C2, ‖v‖ ≤ 1 → ∀ f : C2 → ℝ, Integrable f windowHaar →
      (∀ x, 0 ≤ f x) → (∀ x ∈ closedBall o R, tripleCost P B v x ≤ f x) →
      ∀ j : Fin 3, (∫ x in closedBall o r, ‖fderiv ℝ (fun z => B z j) x v‖^2 ∂windowHaar) ≤
          H * ∫ x, f x ∂windowHaar := by
  let χ : ContDiffBump o := ⟨(r+R)/2,R,by linarith,by linarith⟩
  have hc : ContDiff ℝ ∞ (χ : C2 → ℝ) := χ.contDiff
  have sup : tsupport (χ : C2 → ℝ) ⊆ closedBall o R := χ.tsupport_eq.subset
  have hk := isCompact_closedBall o R
  obtain ⟨ε,C,ep,cp,bd⟩ := compact_triple_symbol hl kn hk hc
  refine ⟨C/ε,div_pos cp ep,?_⟩
  intro P maps hp B hb cl v hv f fi nn cost j
  have one (x) (hx : x ∈ closedBall o r) : (χ : C2 → ℝ) =ᶠ[𝓝 x] 1 :=
    χ.eventuallyEq_one_of_mem_ball (closedBall_subset_ball (by change r < (r+R)/2;linarith) hx)
  have sm (i : Fin 3) := cut_smooth hc sup (B:=fun z => B z i)
    (fun _ _ => (contDiff_pi.mp hb i).contDiffAt) v
  let A := tripleCut χ v B
  have ca : Continuous A := continuous_pi fun i =>
    continuous_iff_continuousAt.mpr fun _ => (dOne_smoothAt (sm i).1.contDiffAt).continuousAt
  have ia : IntegrableOn (fun x => ‖A x‖^2) (closedBall o R) windowHaar :=
    (ca.norm.pow 2).continuousOn.integrableOn_compact hk
  have ip : IntegrableOn (fun x => totalPf (A x)) (closedBall o R) windowHaar :=
    (totalPf_cont.comp ca).continuousOn.integrableOn_compact hk
  have zero : (∫ x in closedBall o R, totalPf (A x) ∂windowHaar) = 0 := by
    unfold totalPf
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ => cut_pf_zero _ hk (sm i).1 (sm i).2
    · exact fun i _ => (pf_continuous.comp ((continuous_apply i).comp ca)).continuousOn.integrableOn_compact hk
  have a := inner_cut_le windowHaar hk measurableSet_closedBall (closedBall_subset_closedBall lt.le)
    hc sup one (B:=fun z => B z j) (fun _ _ => (contDiff_pi.mp hb j).contDiffAt)
      (fun x hx => cl x hx j) v
  have row : (∫ x in closedBall o R, ‖A x j‖^2 ∂windowHaar) ≤
      ∫ x in closedBall o R, ‖A x‖^2 ∂windowHaar :=
    setIntegral_mono_on ((((continuous_apply j).comp ca).norm.pow 2).continuousOn.integrableOn_compact hk)
      ia hk.measurableSet fun x _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ j) 2
  have le (x) (hx : x ∈ closedBall o R) : ε * ‖A x‖^2 + totalPf (A x) ≤ C * f x := by
    refine (bd P maps v hv x hx (A x) (B x)).trans (mul_le_mul_of_nonneg_left (le_trans ?_ (cost x hx)) cp.le)
    unfold coupledCost A tripleCost
    rw [triple_cartan (hp x hx) (hc.differentiable (by simp) x)
      (hb.differentiable (by simp) x) (cl x hx),norm_smul,mul_pow,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (by rw [abs_of_nonneg χ.nonneg];exact χ.le_one))) le_rfl
  have h := setIntegral_mono_on ((ia.const_mul ε).add ip) (fi.restrict.const_mul C) hk.measurableSet le
  simp only [Pi.add_apply] at h
  rw [integral_add (ia.const_mul ε) ip,integral_const_mul,integral_const_mul,zero,add_zero] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ ep,mul_comm]
  exact ((mul_le_mul_of_nonneg_left (a.trans row) ep.le).trans h).trans
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral fi (Eventually.of_forall nn)) cp.le)

end Ricci5.Kummer.Forms.IndependentMarking
