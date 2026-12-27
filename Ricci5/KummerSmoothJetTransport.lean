import Ricci5.KummerSmoothCenterPair
import Ricci5.KummerBianchiProfile

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Transport smoothness through a smooth change of coordinates. The
vector uses the inverse Jacobian. The tensor uses congruence and the
ratio of the squared chart scales. -/
noncomputable section
open Filter Topology Matrix
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Change
local notation "∞" => (⊤ : ℕ∞)
variable {F : E → E} {x : E}

theorem jac_infty (sm : ContDiffAt ℝ ∞ F x) (i j : I) :
    ContDiffAt ℝ ∞ (fun y => jac F y i j) x :=
  (((contDiffAt_pi.mp sm) i).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

set_option maxHeartbeats 1600000 in
theorem transport_vector_smooth {v w : E → E}
    (sm : ContDiffAt ℝ ∞ F x) (unit : IsUnit (jac F x).det)
    (eq : ∀ᶠ y in 𝓝 x, jac F y *ᵥ v y = w (F y)) (reg : ContDiffAt ℝ ∞ w (F x)) :
    ContDiffAt ℝ ∞ v x := by
  have det : ContDiffAt ℝ ∞ (fun y => (jac F y).det) x := by
    simp_rw [Matrix.det_apply']
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    exact contDiffAt_prod fun i _ => jac_infty sm (σ i) i
  have near : ∀ᶠ y in 𝓝 x, (jac F y).det ≠ 0 :=
    det.continuousAt.eventually_ne unit.ne_zero
  have inv := profile_inverse_smooth (A:=jac F) (jac_infty sm) unit.ne_zero
  have pull : ContDiffAt ℝ ∞ (fun y => (jac F y)⁻¹ *ᵥ w (F y)) x := by
    apply contDiffAt_pi.mpr
    intro i
    simp only [Matrix.mulVec,dotProduct]
    exact ContDiffAt.sum fun j _ => (inv i j).mul (((contDiffAt_pi.mp reg) j).comp x sm)
  apply pull.congr_of_eventuallyEq
  filter_upwards [near,eq] with y hy ey
  rw [← ey,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy),Matrix.one_mulVec]

set_option maxHeartbeats 1900000 in
theorem transport_tensor_smooth {A B : E → Square} {a b : ℝ}
    (sm : ContDiffAt ℝ ∞ F x) (ha : a ≠ 0)
    (eq : ∀ᶠ y in 𝓝 x, a • A y = (jac F y)ᵀ * (b • B (F y)) * jac F y)
    (reg : ∀ i j, ContDiffAt ℝ ∞ (fun z => B z i j) (F x)) (i j : I) :
    ContDiffAt ℝ ∞ (fun y => A y i j) x := by
  have pull : ContDiffAt ℝ ∞
      (fun y => a⁻¹ * ((jac F y)ᵀ * (b • B (F y)) * jac F y) i j) x := by
    simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.transpose_apply]
    apply contDiffAt_const.mul
    apply ContDiffAt.sum
    intro l _
    apply ContDiffAt.mul _ (jac_infty sm l j)
    exact ContDiffAt.sum fun r _ =>
      (jac_infty sm r i).mul (contDiffAt_const.mul ((reg r l).comp x sm))
  apply pull.congr_of_eventuallyEq
  filter_upwards [eq] with y hy
  rw [← hy,Matrix.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ ha]

end Ricci5.Kummer.RealGeometry
