import Ricci5.KummerBoltFrameDescent

/-! # The actual Euler pullback on either affine chart agrees with the stationary matrix -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

open EguchiHanson.Link PeriodForm
variable {n : ℕ} {u : EulerShell} {Z : FrameJet.Field}

variable {F : Probe} {j : Fin 4}

open Kummer.Residual
variable {H : Bool → C2 → Form C2} {A : C2 → Form C2} {ξ : ALE.Spin}
  {Q : Space4 → Mat4}

variable [FlatShape]
variable (ha : 0 < a) (h : x ∈ chart a)
include ha h

theorem eval (A : C2 → Form C2) (d : Bool) (u v : Space4) :
    expr A (spherical d a x) (fderiv ℝ (spherical d a) x u)
      (fderiv ℝ (spherical d a) x v) =
    A (point d (ALE.fromEuler a x))
      (vector d (x 0) (ALE.fromEuler a x) (Spatial.θ a x u))
      (vector d (x 0) (ALE.fromEuler a x) (Spatial.θ a x v)) := by
  rw [expr_apply,jacobian ha h,jacobian ha h]
  simp only [spherical,mapped,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem compose (v : Space4) :
    fderiv ℝ (point false) (ALE.fromEuler a x) (fderiv ℝ (ALE.fromEuler a) x v) =
      vector false (x 0) (ALE.fromEuler a x) (Spatial.θ a x v) := by
  have l := (smooth_point (den_pos (ALE.from_mem ha h) false).ne').differentiableAt (by simp)
  have k := (Spatial.from_smooth ha h).differentiableAt (by simp)
  have g := (line (l.comp x k) v).unique (tangent_curve ha h false v)
  rw [fderiv_comp x l k] at g
  exact g

theorem pulled (e : Match H) (d : Bool) (u v : Space4) :
    CapTest.transform a (material H) x u v =
      expr (H d) (spherical d a x) (fderiv ℝ (spherical d a) x u)
        (fderiv ℝ (spherical d a) x v) := by
  rw [eval ha h,e.vector_eq (ALE.from_mem ha h),CapTest.transform,
    Spatial.pull_matrix ha h,material_at,compose ha h,compose ha h]

end Ricci5.BoltFrame
