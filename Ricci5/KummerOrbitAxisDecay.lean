import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitAxisPf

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

set_option synthInstance.maxHeartbeats 500000
local instance instAxisDecayTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open Radial

def profileCost := cutoffDerivativeBound / (2*modeShell^2)

theorem profileCost_nonneg : 0 ≤ profileCost :=
  div_nonneg cutoffDerivativeBound_spec.1 (by positivity)

theorem mode_q_bounds (P : BackgroundScale) (ha : P.S^4 = P.a) (hs : P.S < modeShell)
    (x : affineDomain) :
    let q := capQ P.a modeShell x.val
    q^2 ≤ 2 ∧ P.a^4 ≤ q^2 ∧ (radiusSq x.val)^2 ≤ q^2 := by
  intro q
  let r := radiusSq x.val
  have rn : 0 ≤ r := radiusSq_nonneg _
  have rl : r ≤ 1 := le_trans (show r < coreRadius^2 from x.property).le (core_sq_le.trans (by norm_num))
  have sp := P.hS
  have sl : P.S ≤ 1 := hs.le.trans (by unfold modeShell; nlinarith only [core_sq_le])
  have al : P.a ≤ P.S := ha ▸ pow_le_of_le_one sp.le sl (by decide : 4 ≠ 0)
  have al' := al.trans sl
  have eq : q^2 = r^2 + P.a^4 * cutoff (r/modeShell) := momentum_sq _ _ _
  have z : r^2 ≤ q^2 := eq.symm ▸ le_add_of_nonneg_right
    (mul_nonneg (by positivity) (cutoff_nonneg _))
  refine ⟨?_,?_,z⟩
  · rw [eq]
    have t := (mul_le_of_le_one_right (by positivity : 0 ≤ P.a^4)
      (cutoff_le_one (r/modeShell))).trans (pow_le_one₀ P.ha.le al')
    linarith only [t,pow_le_one₀ rn rl (n:=2)]
  · by_cases h : r ≤ modeShell
    · rw [eq,cutoff_inner ((div_le_one modeShell_pos).mpr h),mul_one]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have a2 : P.a^2 ≤ r := (pow_le_of_le_one P.ha.le al' (by decide : 2 ≠ 0)).trans
      ((al.trans hs.le).trans (le_of_not_ge h))
    rw [show P.a^4 = (P.a^2)^2 by ring]
    exact (pow_le_pow_left₀ (sq_nonneg _) a2 2).trans z

theorem mode_pf_bound (P : BackgroundScale) (ha : P.S^4 = P.a) (hs : P.S < modeShell)
    (x : affineDomain) :
    let q := capQ P.a modeShell x.val
    |modePf P.a modeShell x.val| ≤ (P.a^2 / q^2)^2 * (1 + 5 * profileCost) := by
  intro q
  let c := cutoff (radiusSq x.val / modeShell)
  let w := collarProfile modeShell x.val
  have cn : 0 ≤ c := cutoff_nonneg _
  have cl : c ≤ 1 := cutoff_le_one _
  have p := profileCost_nonneg
  have a := P.ha
  have al : P.a ≤ 1 := by
    rw [←ha]
    exact pow_le_one₀ P.hS.le (hs.le.trans (by unfold modeShell; nlinarith only [core_sq_le]))
  have ql : q^2 ≤ 2 := (mode_q_bounds P ha hs x).1
  have wl : |w| ≤ profileCost := collarProfile_bound _
  have t : |2*c*w*q^2| ≤ 4 * profileCost := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg q),abs_of_nonneg (by positivity : 0 ≤ 2*c)]
    calc
      _ ≤ 2 * 1 * profileCost * 2 := by gcongr
      _ = _ := by ring
  have eq : capD P.a modeShell x.val = 1 + P.a^4 * w := by
    unfold capD Radial.density w collarProfile
    ring
  have k : |capD P.a modeShell x.val * c^2| ≤ 1 + profileCost := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg c),eq]
    apply (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ cn cl)).trans
    apply (abs_add_le _ _).trans
    rw [abs_one,abs_mul,abs_of_nonneg (by positivity : 0 ≤ P.a^4)]
    gcongr
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ a.le al)).trans wl
  have l := (abs_sub _ _).trans (add_le_add t k)
  change |(P.a^2 / (Real.pi*q^2))^2 * (2*c*w*q^2 - capD P.a modeShell x.val*c^2) / 4| ≤ _
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (capQ_pos a modeShell_pos _))
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ Real.pi))) 2)
    (by linarith only [l]) (abs_nonneg _) (sq_nonneg _)

end Ricci5.Kummer.Forms.IndependentMarking
