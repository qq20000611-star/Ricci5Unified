import Ricci5.FibreCometricHessian
import Mathlib.Analysis.Matrix.Order

/-! Bochner identity for the connection Laplacian on covectors.
No flatness or normalisation at the point is assumed. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

namespace Bochner
variable {b c : CoordinateSpace d → CoordinateSpace d}

def gradSquare (H R : CoordinateMatrix d) : ℝ :=
  ∑ i, ∑ k, H i k * contract H (R k) (R i)

theorem gradSquare_trace (H R : CoordinateMatrix d) :
    gradSquare H R=trace (H*(R*H*Rᴴ)) := by
  have a (k i : Fin d) : contract H (R k) (R i)=(R*H*Rᴴ) k i := by
    simp only [contract,Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [gradSquare,a,trace,diag_apply]
  rfl

open scoped MatrixOrder in
theorem gradSquare_nonneg {H : CoordinateMatrix d} (h : H.PosSemidef)
    (R : CoordinateMatrix d) : 0≤gradSquare H R := by
  have a := h.mul_mul_conjTranspose_same R
  obtain ⟨B,e⟩ : ∃ B : CoordinateMatrix d, H=Bᴴ*B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [gradSquare_trace]
  conv_rhs => arg 1; lhs; rw [e]
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact (a.mul_mul_conjTranspose_same B).trace_nonneg

theorem bochner_eq (h : RegularAt g q) (a : ∀ j, ContDiffAt ℝ 2 (fun y => b y j) q) :
    scalarLap g (pair g b b) q = 2*(
      contract (g q)⁻¹ (roughOne g b q) (b q) + gradSquare (g q)⁻¹ (gradOne g b q)) := by
  have w : roughOne g b q =
      ∑ i, ∑ k, (g q)⁻¹ i k • (fun j => nablaTensor g (gradOne g b) q i k j) := by
    funext j
    simp [Finset.sum_apply,roughOne]
  rw [w,← test_apply]
  have fac (x y : ℝ) : x*(2*y)=2*(x*y) := by ring
  simp only [map_sum,map_smul,smul_eq_mul,test_apply,scalarLap,sq_hess h a,gradSquare,
    Finset.mul_sum,mul_add,Finset.sum_add_distrib,fac]

theorem subharmonic (h : RegularAt g q) (a : ∀ j, ContDiffAt ℝ 2 (fun y => b y j) q)
    (e : ∀ j, roughOne g b q j=0) :
    0≤scalarLap g (pair g b b) q := by
  rw [bochner_eq h a,show roughOne g b q=0 from funext e,contract_dot,zero_dotProduct,zero_add]
  exact mul_nonneg (by norm_num) (gradSquare_nonneg h.at_point.inv.posSemidef _)

end Bochner
end Ricci5.LocalMetric.ShiftedSlice
