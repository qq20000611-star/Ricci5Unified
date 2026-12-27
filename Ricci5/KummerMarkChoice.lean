import Ricci5.KummerMarkAnnular

/-! # A compact cross-section for the allowed period directions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

def directions : Set Spin := {v | magnitude v = 1 ∧ |v 2| ≤ 1/3}

theorem directions_compact : IsCompact directions := by
  have cl : IsClosed directions := by
    apply IsClosed.inter
    · apply isClosed_eq _ continuous_const
      unfold magnitude horizontal; fun_prop
    · exact isClosed_le (f:=fun v : Spin => |v 2|) (g:=fun _ => (1:ℝ)/3) (by fun_prop) continuous_const
  refine (isCompact_closedBall (0:Spin) 1).of_isClosed_subset cl ?_
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
  have k := magnitude_sq p
  rw [hp.1,horizontal_sq] at k
  intro i
  rw [Real.norm_eq_abs,abs_le]
  fin_cases i <;> norm_num <;> constructor <;>
    nlinarith [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2)]

theorem allowed (k : v ∈ directions) : Band v := by
  have t := magnitude_sq v
  rw [k.1] at t
  have m := abs_le.mp k.2
  constructor
  · exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr m.2) (sub_nonneg.mpr m.1)])
  · rw [k.1,div_one]
    exact k.2.trans_lt (by norm_num)

theorem to_directions (p : 0 < magnitude v) (t : |v 2 / magnitude v| ≤ 1/3) :
    (magnitude v)⁻¹ • v ∈ directions := by
  refine ⟨by rw [magnitude_scale _ (inv_pos.mpr p),inv_mul_cancel₀ p.ne'],?_⟩
  simpa only [Pi.smul_apply,smul_eq_mul,←div_eq_inv_mul] using t

end Ricci5.Mark
