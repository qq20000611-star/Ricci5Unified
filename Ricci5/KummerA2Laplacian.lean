import Ricci5.KummerA2Band

/-! # The trace of the Hessian in the five lifted directions -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {a : ℝ → ℝ} {P Q : E → ℝ} {z : Y}


def packet (a : ℝ → ℝ) := term a (fun _ => 1)
theorem packet_apply (a : ℝ → ℝ) (z : Y) : packet a z = a z.1 * gaussian z := by
  simp [packet,term]

theorem Lag.band (h : Lag a) : Band (packet a) := .base h (.const _)

theorem inner_e (x : E) (j : Ix) : ⟪x,e j⟫ = x j := by
  simp [e,EuclideanSpace.inner_single_right]

theorem inner_deriv (j : Ix) (x : E) :
    HasDerivAt (fun t : ℝ => ⟪x+t•e j,e j⟫) 1 0 := by
  simpa [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] using!
    (hasDerivAt_id' (0:ℝ)).const_add ⟪x,e j⟫

theorem packet_space (h : Lag a) (j : Ix) :
    pd (some j) (packet a) = term (axisFactor a) (fun x => ⟪x,e j⟫) := by
  rw [packet,pd_space (Q:=fun _ => 0) h (.const 1) j (fun x => hasDerivAt_const _ _)]
  funext x; simp [term]

theorem twice_space (h : Lag a) (j : Ix) (z : Y) :
    pd (some j) (pd (some j) (packet a)) z =
      axisFactor a z.1 * gaussian z + axisFactor (axisFactor a) z.1 * gaussian z * z.2 j ^ 2 := by
  rw [packet_space h,pd_space (Q:=fun _ => 1) h.axis (.form _) j (inner_deriv j)]
  simp only [term,inner_e,mul_one,sq]

def lap (k : Field) (z : Y) := ∑ i, pd (some i) (pd (some i) k) z

theorem packet_lap (h : Lag a) (z : Y) :
    lap (packet a) z = 5*(axisFactor a z.1 * gaussian z) +
      lagFactor a z.1 * gaussian z * ‖z.2‖^2 := by
  simp only [lap,twice_space h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Ix,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,←EuclideanSpace.real_norm_sq_eq]
  simp only [axisFactor,lagFactor,Nat.cast_ofNat]
  ring

end Ricci5.Kummer.AxisHeat
