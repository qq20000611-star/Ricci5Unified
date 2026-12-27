import Ricci5.KummerOrbitMetricSpatialFamily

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


open scoped Matrix.Norms.Operator

/-- Relative output coordinates of the exact periods when the gluing data use u. -/
def forwardShift (a : ℝ) (p u : Labels) := changeLabels (-(a^4)) (p+u) - p

def correctedPeriods (a : ℝ) (p u : Labels) : Labels := a^2 • changeLabels (-(a^4)) (p+u)

theorem forward_identity (a : ℝ) (p u : Labels) :
    p + forwardShift a p u = changeLabels (-(a^4)) (p+u) := add_sub_cancel _ _

theorem corrected_identity (a : ℝ) (p u : Labels) :
    relativePeriod a p (forwardShift a p u) = correctedPeriods a p u := by
  change a^2 • (p + forwardShift a p u) = _
  rw [forward_identity]
  rfl

theorem forward_control {C d : ℝ} (hd : 0 < d) :
    ∃ (ε : ℝ) (K : ℕ → ℝ), 0 < ε ∧ (∀ n, 0 < K n) ∧
    ∀ a ∈ Ioo (0:ℝ) ε, ∀ p : Labels, ‖p‖ ≤ C → ∀ u ∈ ball (0:Labels) (d/2),
      forwardShift a p u ∈ ball (0:Labels) d ∧
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (forwardShift a p) u ∧
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun z => normalizer a (p+z)) u ∧
      preimageShift a p (forwardShift a p u) = u ∧
      (∀ n, ‖iteratedFDeriv ℝ n (forwardShift a p - id) u‖ ≤ K n * a^4) ∧
      (∀ n, ‖iteratedFDeriv ℝ n (correctedPeriods a p - relativePeriod a p) u‖ ≤ K n * a^6) := by
  obtain ⟨r,K,rp,kp,get⟩ := uniform_jets (C+d)
  have small : ∀ᶠ a : ℝ in 𝓝 0, a^4 < r ∧ K 0 * a^4 < d/2 := by
    exact ((continuous_id.pow 4).continuousAt.eventually_lt continuousAt_const
      (by simpa using rp)).and ((continuous_const.mul (continuous_id.pow 4)).continuousAt.eventually_lt
        continuousAt_const (by simpa using half_pos hd))
  obtain ⟨ε,ep,inc⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨ε,K,ep,kp,?_⟩
  intro a ha p hp u hu
  obtain ⟨ar,ak⟩ := inc (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos ha.1]; exact ha.2))
  have ap : |-(a^4)| = a^4 := by rw [abs_neg,abs_of_nonneg (by positivity)]
  have ku : ‖p+u‖ ≤ C+d := (norm_add_le _ _).trans
    (add_le_add hp ((mem_ball_zero_iff.mp hu).le.trans (half_lt_self hd).le))
  obtain ⟨reg,bound⟩ := get (-(a^4)) (ap.trans_le ar.le) _ ku
  have e : (forwardShift a p - id) = fun z => (changeLabels (-(a^4)) - (id : Labels → Labels)) (p+z) := by
    funext z
    simp only [Pi.sub_apply,forwardShift,id_eq]
    abel
  have b (n : ℕ) : ‖iteratedFDeriv ℝ n (forwardShift a p - id) u‖ ≤ K n * a^4 := by
    rw [e,iteratedFDeriv_comp_add_left]
    simpa only [ap] using bound n
  have sm : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (forwardShift a p) u :=
    (reg.2.1.comp u (contDiffAt_const.prodMk (contDiffAt_const.add contDiffAt_id))).sub contDiffAt_const
  refine ⟨?_,sm,?_,?_,b,?_⟩
  · have bl : ‖forwardShift a p u-u‖ ≤ K 0 * a^4 := by simpa using b 0
    rw [mem_ball_zero_iff]
    have h := norm_add_le (forwardShift a p u-u) u
    rw [sub_add_cancel] at h
    linarith [mem_ball_zero_iff.mp hu]
  · exact reg.2.2.2.2.2.comp u (argument_smooth.contDiffAt.comp u
      (contDiffAt_const.prodMk (contDiffAt_const.add contDiffAt_id)))
  · have inv := reg.2.2.1
    simp only [neg_neg] at inv
    rw [preimageShift,forward_identity,inv,add_sub_cancel_left]
  · intro n
    have r : correctedPeriods a p - relativePeriod a p = a^2 • (forwardShift a p - id) := by
      funext z
      rw [Pi.sub_apply,←corrected_identity]
      change a^2 • (p + forwardShift a p z) - a^2 • (p+z) = a^2 • (forwardShift a p z - z)
      rw [←smul_sub,add_sub_add_left_eq_sub]
    have sn : ContDiffAt ℝ n (forwardShift a p - id) u := (sm.of_le le_top).sub contDiffAt_id
    rw [r,iteratedFDeriv_const_smul_apply sn,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a)]
    exact (mul_le_mul_of_nonneg_left (b n) (sq_nonneg a)).trans_eq (by ring)

end Ricci5.Kummer.Forms.IndependentMarking
