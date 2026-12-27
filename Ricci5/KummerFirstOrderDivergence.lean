import Ricci5.KummerFirstOrderLocalL2

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Zeroth-order terms created by differentiating the coefficients.
The divergence below differentiates the product, including the matrix. -/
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

def jetCoefficientDerivative (A : C2 → SystemMatrix) (x : C2) : SystemMatrix :=
  fun k d => fderiv ℝ (fun y => A y k d) x (tangentBasis d.1)

def lowerJet (B : SystemMatrix) (v : GaugeVector) : GaugeVector :=
  jetAction B (fun d => v d.2)

def divergenceRows (A : C2 → SystemMatrix) (u : ChartVector) (x : C2) (k : Fin 4) :=
  ∑ d : JetIndex, fderiv ℝ (fun y => A y k d * u d.2 y) x (tangentBasis d.1)

theorem jetCoefficientDerivative_cont {A : C2 → SystemMatrix} {x : C2}
    (ha : ContDiffAt ℝ ∞ A x) : ContinuousAt (jetCoefficientDerivative A) x := by
  apply continuousAt_pi.mpr
  intro k
  apply continuousAt_pi.mpr
  intro d
  have sm := contDiffAt_pi.mp (contDiffAt_pi.mp ha k) d
  exact (sm.fderiv_right (m:=(⊤ : ℕ∞)) (by simp)).continuousAt.clm_apply continuousAt_const

theorem divergenceRows_split {A : C2 → SystemMatrix} {x : C2}
    (ha : ContDiffAt ℝ ∞ A x) {u : ChartVector} (hu : ∀ i, ContDiff ℝ ∞ (u i)) :
    divergenceRows A u x = principalRows A u x + lowerJet (jetCoefficientDerivative A x) (valueAt u x) := by
  funext k
  simp only [divergenceRows,Pi.add_apply,principalRows,lowerJet,jetAction,
    firstJetAt,valueAt,jetCoefficientDerivative,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  have sm := contDiffAt_pi.mp (contDiffAt_pi.mp ha k) d
  rw [fderiv_fun_mul (sm.differentiableAt (by simp)) ((hu d.2).differentiable (by simp) x),
    _root_.add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,mul_comm (u d.2 x)]

theorem divergenceRows_off (A : C2 → SystemMatrix) {u : ChartVector}
    {x : C2} (hx : ∀ j, x ∉ tsupport (u j)) : divergenceRows A u x = 0 := by
  funext k
  apply Finset.sum_eq_zero
  intro d _
  have e : (fun y => A y k d * u d.2 y) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (hx d.2)] with y hy
    change u d.2 y = 0 at hy
    rw [hy,mul_zero]
  rw [e.fderiv_eq]
  simp

theorem LocalJetTest.divergence_integrable {u : ChartVector} {U : Set C2}
    (hu : LocalJetTest u U) {A : C2 → SystemMatrix} (ha : ∀ x ∈ U, ContDiffAt ℝ ∞ A x) :
    Integrable (fun x => realEnergy (divergenceRows A u x)) windowHaar := by
  apply hu.energy_integrable
  · intro x hx
    apply realEnergy_cont.continuousAt.comp (f:=divergenceRows A u)
    apply continuousAt_pi.mpr
    intro k
    unfold divergenceRows
    apply probe_sum_cont
    intro d
    have sm := contDiffAt_pi.mp (contDiffAt_pi.mp (ha x hx) k) d
    exact ((sm.mul (hu.smooth d.2).contDiffAt).fderiv_right (m:=(⊤ : ℕ∞))
      (by simp)).continuousAt.clm_apply continuousAt_const
  · intro x hx
    simp [divergenceRows_off A hx,realEnergy]

theorem LocalJetTest.value_integrable {u : ChartVector} {U : Set C2}
    (hu : LocalJetTest u U) :
    Integrable (fun x => realEnergy (valueAt u x)) windowHaar := by
  apply hu.energy_integrable
  · intro x _
    have c : Continuous (valueAt u) := continuous_pi fun j => (hu.smooth j).continuous
    exact (realEnergy_cont.comp c).continuousAt
  · intro x hx
    simp [realEnergy,valueAt,fun j => image_eq_zero_of_notMem_tsupport (hx j)]

theorem lowerJet_bound (b : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ B : SystemMatrix, ‖B‖ ≤ b →
      ∀ v : GaugeVector, realEnergy (lowerJet B v) ≤ L * realEnergy v := by
  let S := Metric.sphere (0:GaugeVector) 1
  let K := Metric.closedBall (0:SystemMatrix) b
  let W (p : SystemMatrix × GaugeVector) := realEnergy (lowerJet p.1 p.2)
  let D (p : SystemMatrix × GaugeVector) := realEnergy p.2
  have cp : IsCompact (K ×ˢ S) := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have pos (p) (hp : p ∈ K ×ˢ S) : 0 < D p := by
    apply realEnergy_pos
    intro e
    have hs := hp.2
    simp [e,S] at hs
  have cw : Continuous W := by unfold W realEnergy lowerJet jetAction; fun_prop
  have cd : Continuous D := realEnergy_cont.comp continuous_snd
  obtain ⟨l,hl⟩ := cp.exists_bound_of_continuousOn
    (cw.continuousOn.div cd.continuousOn fun p hp => (pos p hp).ne')
  let L := |l|+1
  refine ⟨L,by unfold L; positivity,?_⟩
  intro B hb v
  by_cases hz : v = 0
  · simp [hz,realEnergy,lowerJet,jetAction]
  let t := ‖v‖⁻¹
  let p := (B,t • v)
  have hp : p ∈ K ×ˢ S := by
    constructor
    · simpa [K,p,Metric.mem_closedBall] using hb
    · rw [Metric.mem_sphere,dist_zero_right]
      exact norm_smul_inv_norm hz
  have le : W p / D p ≤ L := by
    have k : ‖W p / D p‖ ≤ l := hl p hp
    rw [Real.norm_eq_abs] at k
    exact (le_abs_self _).trans (k.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  have e := (div_le_iff₀ (pos p hp)).mp le
  have m : lowerJet B (t • v) = t • lowerJet B v := jetAction_scale B t (fun d => v d.2)
  simp only [W,D,p,m,realEnergy_scale] at e
  rw [mul_left_comm L] at e
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hz)
  exact le_of_mul_le_mul_left e (by positivity : 0 < t^2)

theorem realEnergy_split (v w : GaugeVector) :
    realEnergy v ≤ 2 * realEnergy (v+w) + 2 * realEnergy w := by
  unfold realEnergy
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.add_apply]
  nlinarith [sq_nonneg (v i + 2 * w i)]

end Ricci5.Kummer.Forms.IndependentMarking
