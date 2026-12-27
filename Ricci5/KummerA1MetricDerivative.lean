import Ricci5.KummerA1Covariant

/-! # Differentiating the pulled-back metric via the moving frame -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


theorem cov_algebra (B P W J : Matrix Ix Ix ℝ) :
    (Pᵀ * B + Jᵀ * (Wᵀ * B + B * W)) * J + Jᵀ * B * P =
      (P + W * J)ᵀ * B * J + Jᵀ * B * (P + W * J) := by
  simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  abel

theorem smooth_substitute (g : SM D' G) (h : smoothMap D φ) (v : MapsTo (lift φ) D D') :
    SM D (substitute G φ) := fun i j => (g i j).compose h v

theorem smooth_jac (h : smoothMap D φ) : SM D (jac φ) :=
  fun i j => (h.part i).partial (some j)

theorem pulled_deriv [OpenD D'] (g : MetricData D' a k G) (h : smoothMap D φ)
    (v : MapsTo (lift φ) D D') (d : Ix) (e : z ∈ D) :
    mat (MX d (pulled G φ)) z =
      (covariant G φ d z)ᵀ * mat G (lift φ z) * mat (jac φ) z +
      (mat (jac φ) z)ᵀ * mat G (lift φ z) * covariant G φ d z := by
  have j := smooth_jac h
  have b := smooth_substitute g.reg.smooth h v
  rw [pulled,MX,(j.tr.mm_reg b).deriv j _ e,j.tr.deriv b _ e,
    mat_Dtr,mat_mm,mat_tr,mat_substitute]
  have l : mat (MD (some d) (substitute G φ)) z = _ := substituted_compat g h v d e
  rw [l]
  exact cov_algebra _ _ _ _

end Ricci5.Kummer.AxisChart
