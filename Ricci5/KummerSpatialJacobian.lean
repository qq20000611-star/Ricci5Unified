import Ricci5.KummerSpatialRadial

/-! # Invertible derivative of the stationary radial chart on its whole regular locus -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

open ALE (fromEuler toEuler eulerJac Spin)
variable {b r : ℝ} {v w : Spin}

def equiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (f : X →L[ℝ] X) (h : Function.Injective f) : X ≃L[ℝ] X :=
  (LinearEquiv.ofBijective f.toLinearMap ⟨h,(LinearMap.injective_iff_surjective.mp h)⟩).toContinuousLinearEquiv

variable (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem from_smooth : ContDiffAt ℝ ∞ (fromEuler a) x := by
  have d := sub_pos.mpr (pow_lt_pow_left₀ hx.1 ha.le (by decide : 4 ≠ 0))
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [fromEuler,discRoot] <;> fun_prop (disch := exact d.ne')

theorem jac_eq : fderiv ℝ (fromEuler a) x = multiply (eulerJac a x) := by
  apply ext
  intro i
  funext j
  have f := (from_smooth ha hx).differentiableAt (by simp)
  have e := (hasFDerivAt_apply (𝕜:=ℝ) j (fromEuler a x)).comp x f.hasFDerivAt
  rw [multiply_unit,←ALE.coordinate_jac ha hx]
  exact (DFunLike.congr_fun e.fderiv (unit i)).symm

theorem jac_inj : Function.Injective (fderiv ℝ (fromEuler a) x) := by
  rw [jac_eq ha hx]
  have h := isUnit_iff_ne_zero.mp (invert ha hx)
  rw [←ALE.coframe_change ha hx,Matrix.det_mul] at h
  exact mulVec_injective_of_det_ne_zero (mul_ne_zero_iff.mp h).2

def relabel (ha : 0 < a) (hx : x ∈ chart a) : Change Space4 :=
  change ((from_smooth ha hx).of_le (by simp)) (equiv _ (jac_inj ha hx)) rfl

theorem relabel_eq (z : Space4) : (relabel ha hx).J z = multiply (eulerJac a x) z :=
  DFunLike.congr_fun (jac_eq ha hx) z

end Ricci5.Spatial
