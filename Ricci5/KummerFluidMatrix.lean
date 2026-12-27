import Ricci5.KummerFluidTransfer
import Ricci5.KummerIntrinsicLow

/-! # A lifted change of chart and its action on spatial forms -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Fluid

open Kummer.Residual (Form Jet Sharp spatial Frame Pullback Regular ricci ricciForm)
open Kummer.AxisHeat (Ix)
open Canvas (Room frame recenter)
open BaseMetric (tangent)
open LocalMetric Matrix
variable {g h : MetricField} {φ : Space5 → Space5} {x : Space5} {p : Room} {o : ℝ}

def lift (o : ℝ) (φ : Space5 → Space5) (p : Room) :=
  tangent.symm (φ (tangent (recenter o p)))

def field (g : MetricField) := Relabel.field tangent (Spatial.form ∘ g)

theorem jacobian (d : DifferentiableAt ℝ φ x) :
    fderiv ℝ φ x = Spatial.multiply (jac φ x) := by
  apply Spatial.ext
  intro i
  funext j
  rw [Spatial.multiply_unit]
  have e := (hasFDerivAt_apply (𝕜 := ℝ) j (φ x)).comp x d.hasFDerivAt
  exact congrArg (fun L : Space5 →L[ℝ] ℝ => L (Spatial.unit i)) e.fderiv.symm

theorem pull_matrix (d : DifferentiableAt ℝ φ x) (M : MetricMatrix) (v w : Space5) :
    Spatial.form ((jac φ x)ᵀ * M * jac φ x) v w =
      Spatial.form M (fderiv ℝ φ x v) (fderiv ℝ φ x w) := by
  rw [jacobian d,Spatial.apply,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,
    vecMul_transpose]
  rfl

theorem lift_smooth (d : ContDiffAt ℝ 2 φ (tangent (recenter o p))) :
    ContDiffAt ℝ 2 (lift o φ) p := by
  have t : ContDiffAt ℝ 2 (fun y => tangent (recenter o y)) p := by
    unfold recenter
    fun_prop
  exact tangent.symm.contDiff.contDiffAt.comp p (d.comp p t)

theorem lift_deriv (d : DifferentiableAt ℝ φ (tangent (recenter o p))) (v : Room) :
    tangent (fderiv ℝ (lift o φ) p v) =
      fderiv ℝ φ (tangent (recenter o p)) (tangent v) := by
  have t := tangent.hasFDerivAt.comp p ((hasFDerivAt_id p).add_const (o,(0 : Kummer.CanonicalForm.C2)))
  have e := tangent.symm.hasFDerivAt.comp p (d.hasFDerivAt.comp p t)
  rw [show fderiv ℝ (lift o φ) p = _ from e.fderiv]
  exact tangent.apply_symm_apply _

end Ricci5.Fluid
