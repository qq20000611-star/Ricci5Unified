import Ricci5.KummerA1AxisIdentity

/-! # Covariant derivatives of the spatial coordinate frame -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


def alongConn (G : MF Ix) (φ : Position) (d : Ix) (z : Y) : Matrix Ix Ix ℝ :=
  ∑ i, jac φ i d z • mat (conn G i) (lift φ z)

def covariant (G : MF Ix) (φ : Position) (d : Ix) (z : Y) : Matrix Ix Ix ℝ :=
  mat (MX d (jac φ)) z + alongConn G φ d z * mat (jac φ) z

theorem covariant_apply (G : MF Ix) (φ : Position) (d k b : Ix) (z : Y) :
    covariant G φ d z k b =
      X d (jac φ k b) z + ∑ i, ∑ j,
        jac φ i d z * (gamma G k i j (lift φ z) * jac φ j b z) := by
  simp only [covariant,alongConn,Matrix.add_apply,Matrix.sum_mul,Matrix.sum_apply,
    Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum]
  rfl

theorem substituted_deriv (g : SM D' G) (h : smoothMap D φ)
    (v : MapsTo (lift φ) D D') (d : Ix) (e : z ∈ D) :
    mat (MX d (substitute G φ)) z =
      ∑ i, jac φ i d z • mat (MX i G) (lift φ z) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.sum_apply]
  exact lift_spatial (g i j) h v d e

theorem substituted_compat [OpenD D'] (g : MetricData D' a k G) (h : smoothMap D φ)
    (v : MapsTo (lift φ) D D') (d : Ix) (e : z ∈ D) :
    mat (MX d (substitute G φ)) z =
      (alongConn G φ d z)ᵀ * mat G (lift φ z) + mat G (lift φ z) * alongConn G φ d z := by
  rw [substituted_deriv g.reg.smooth h v d e]
  simp only [alongConn,Matrix.transpose_sum,Matrix.transpose_smul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,←Finset.sum_add_distrib,←smul_add,g.compatible _ (v e)]

end Ricci5.Kummer.AxisChart
