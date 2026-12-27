import Ricci5.FibreCovector
import Ricci5.KummerConeLiouville

/-! Real components of the connection Laplacian for any constant
positive scalar multiple of the Euclidean metric in four dimensions. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.FlatCone
open Hopf

open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => LocalMetric.partialDeriv

def flatMetric (c : ℝ) (_ : Source) : CoordinateMatrix 4 := c • (1 : CoordinateMatrix 4)

theorem flat_connection (c : ℝ) (x : Source) (i j k : Fin 4) :
    christoffel (flatMetric c) x i j k=0 := by
  simp [christoffel,flatMetric,LocalMetric.partialDeriv]

theorem flat_inverse {c : ℝ} (hc : 0<c) (x : Source) :
    (flatMetric c x)⁻¹ = c⁻¹ • (1 : CoordinateMatrix 4) := by
  apply Matrix.inv_eq_left_inv
  rw [flatMetric,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]

theorem flat_grad (c : ℝ) (b : Source → Source) (x : Source) (i j : Fin 4) :
    gradOne (flatMetric c) b x i j=D (fun y => b y j) i x := by
  simp [gradOne,connOne,flat_connection]

theorem rough_flat {c : ℝ} (hc : 0<c) (b : Source → Source) (x : Source) (j : Fin 4) :
    roughOne (flatMetric c) b x j = c⁻¹ * lap (fun y => b y j) x := by
  simp only [roughOne,flat_inverse hc,Matrix.smul_apply,smul_eq_mul,nablaTensor,
    flat_grad,flat_connection,zero_mul,Finset.sum_const_zero,sub_zero]
  simp [lap,Matrix.one_apply,Finset.mul_sum]

theorem cone_rough_zero {c δ : ℝ} (hc : 0<c) (lo : -2<δ) (hi : δ<0)
    {b : Source → Source}
    (s : ∀ j x, x≠0 → ContDiffAt ℝ 2 (fun y => b y j) x)
    (d : ∀ x, x≠0 → ∀ j, roughOne (flatMetric c) b x j=0)
    (w : ∀ j, ∃ C : ℝ, ∀ x, x≠0 → |b x j|≤C*mass x^(δ/2))
    {x : Source} (hx : x≠0) : b x=0 := by
  funext j
  obtain ⟨C,hC⟩ := w j
  apply harmonic_zero_of_weight lo hi (s j) _ hC hx
  intro y hy
  exact (mul_eq_zero.mp ((rough_flat hc b y j).symm.trans (d y hy j))).resolve_left
    (inv_ne_zero hc.ne')

end Ricci5.Kummer.FlatCone
