import Ricci5.KummerIndependentNonlinear

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The small Lipschitz factor for the nonlinear right hand side in the
physical weight. This estimate is prior to application of the elliptic inverse. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000
open Matrix Metric
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)
open FibreWeight
open Gram.Nonlinear

def errorSize (a : ℝ) := a^(117/32:ℝ)
def gain (a : ℝ) := a^(77/32:ℝ)
def physicalWeight (a : ℝ) (y : Resolved) := radiusAt a y ^ (5/4:ℝ)

theorem physicalWeight_pos {a : ℝ} (ha : 0 < a) (y : Resolved) : 0 < physicalWeight a y :=
  Real.rpow_pos_of_pos (ha.trans_le (radius_lower ha y)) _

theorem lose_weight {a T : ℝ} (ha : 0 < a) {y : Resolved} {B : Mat}
    (h : physicalWeight a y * ‖B‖ ≤ T*errorSize a) : ‖B‖ ≤ T*gain a := by
  have w : a^(5/4:ℝ) ≤ physicalWeight a y :=
    Real.rpow_le_rpow ha.le (radius_lower ha y) (by norm_num)
  have e : errorSize a = gain a * a^(5/4:ℝ) := by
    rw [errorSize,gain,← Real.rpow_add ha]; norm_num
  rw [e,←mul_assoc] at h
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ha (5/4:ℝ))
  rw [mul_comm ‖B‖]
  exact (mul_le_mul_of_nonneg_right w (norm_nonneg _)).trans h

theorem gain_small (T L : ℝ) {b : ℝ} (bp : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r,
      T*gain (R^8) < b ∧ 2*L*T*gain (R^8) < 1/2 := by
  have ct : Continuous (fun R : ℝ => gain (R^8)) :=
    (continuous_id.pow 8).rpow_const (fun _ => Or.inr (by norm_num))
  have small : ∀ᶠ R in 𝓝 (0:ℝ), T*gain (R^8) < b ∧ 2*L*T*gain (R^8) < 1/2 := by
    exact ((continuous_const.mul ct).continuousAt.eventually_lt continuousAt_const
      (by norm_num [gain]; exact bp)).and
      ((continuous_const.mul ct).continuousAt.eventually_lt continuousAt_const (by norm_num [gain]))
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp small
  exact ⟨r,rp,fun R hr => inc (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos hr.1]; exact hr.2))⟩

def SolvesAt (M : IndependentMarking) (y : Resolved) (B : Mat) : Prop :=
  let A := M.response y B
  A.IsSymm ∧ A.trace = 0 ∧ ∃ t : ℝ, 0 < t ∧
    (1+A)*normalized (M.wedgeDensity y)*(1+A).transpose - B*B.transpose = t • (1 : Mat)

def ResponseEstimate (M : IndependentMarking) (a T K L : ℝ) : Prop :=
  ∀ y : Resolved, ∀ B : Mat, physicalWeight a y * ‖B‖ ≤ T*errorSize a →
    M.SolvesAt y B ∧
    physicalWeight a y * ‖M.response y B‖ ≤ (K+T/2)*errorSize a ∧
    ∀ V : Mat, physicalWeight a y * ‖V‖ ≤ T*errorSize a →
      physicalWeight a y * ‖M.response y B - M.response y V‖ ≤
        2*L*T*gain a * (physicalWeight a y * ‖B-V‖)

theorem weighted_response (C : ℝ) {T : ℝ} (ht : 0 < T) :
    ∃ r K L : ℝ, 0 < r ∧ 0 < K ∧ 0 < L ∧
    ∀ R ∈ Ioo (0:ℝ) r, 2*L*T*gain (R^8) < 1/2 ∧
    ∀ (p u : Periods) (s : Tip → Bool) (M : IndependentMarking),
      M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → M.ResponseEstimate (R^8) T K L := by
  obtain ⟨r,b,K,L,rp,bp,kp,lp,solve⟩ := independent_response C
  obtain ⟨d,dp,hit⟩ := gain_small T L bp
  refine ⟨min r d,K,L,lt_min rp dp,kp,lp,?_⟩
  intro R hr
  obtain ⟨rl,rt⟩ := lt_min_iff.mp hr.2
  obtain ⟨fit,small⟩ := hit R ⟨hr.1,rt⟩
  refine ⟨small,?_⟩
  intro p u s M h hm y B hB
  let a := R^8
  have ha := pow_pos hr.1 8
  have wp := physicalWeight_pos ha y
  obtain ⟨z,sol⟩ := solve R ⟨hr.1,rl⟩ p u s M h hm y
  have bl := lose_weight ha hB
  obtain ⟨sym,tr,eqn,diff⟩ := sol B (bl.trans_lt fit)
  have bd (V : Mat) (hv : physicalWeight a y * ‖V‖ ≤ T*errorSize a) :
      physicalWeight a y * ‖M.response y B - M.response y V‖ ≤
        2*L*T*gain a * (physicalWeight a y * ‖B-V‖) := by
    have vl := lose_weight ha hv
    have fac : L*(‖B‖+‖V‖) ≤ 2*L*T*gain a :=
      (mul_le_mul_of_nonneg_left (add_le_add bl vl) lp.le).trans_eq (by unfold a; ring)
    refine (mul_le_mul_of_nonneg_left (diff V (vl.trans_lt fit)) wp.le).trans ?_
    rw [← mul_assoc (physicalWeight a y),mul_comm (physicalWeight a y) (L*_),
      mul_assoc]
    exact mul_le_mul_of_nonneg_right fac (mul_nonneg wp.le (norm_nonneg _))
  refine ⟨⟨sym,tr,eqn⟩,?_,bd⟩
  have ep : 0 < errorSize a := Real.rpow_pos_of_pos ha _
  have dz := bd 0 (by rw [norm_zero,mul_zero]; exact (mul_pos ht ep).le)
  rw [sub_zero B] at dz
  have δ := dz.trans ((mul_le_mul_of_nonneg_right small.le (mul_nonneg wp.le (norm_nonneg B))).trans
    (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 1/2)))
  refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (M.response y B) (M.response y 0)) wp.le).trans ?_
  rw [mul_add]
  exact (add_le_add δ z).trans_eq (by unfold errorSize; ring)

end Ricci5.Kummer.Forms.IndependentMarking
