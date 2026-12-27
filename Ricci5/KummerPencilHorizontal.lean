import Ricci5.KummerPencilFamily
import Ricci5.KummerPencilProduct
import Ricci5.KummerPencilSheet

/-! # Velocity and shear through second order in the adapted frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}

namespace Sheet
variable {H : Sheet X}

theorem tangent_deriv (u : Stroke) (p : Space X) :
    HasFDerivAt (fun y : Space X => u.tangent y.1) (q.smulRight u.bend) p :=
  ((q (X:=X)).hasFDerivAt.smul_const u.bend).const_add u.slope

theorem tangent_smooth (u : Stroke) :
    ContDiff ℝ ∞ (fun y : Space X => u.tangent y.1) := by unfold Stroke.tangent; fun_prop

variable (g : H.Regular u.value x)
include g

theorem regular_horizontal : ContDiffAt ℝ ∞ (H.horizontal u) (0,x) :=
  ((smooth g.2).clm_apply (tangent_smooth u).contDiffAt).neg

theorem regular_generator : ContDiffAt ℝ ∞ (H.generator u) (0,x) :=
  ((smooth g.2).clm_apply contDiffAt_const).neg

theorem slope_at (p : Space X) : H.slope u x p = -first H.lift u x p u.speed := by
  unfold slope generator
  rw [fderiv_fun_neg,neg_apply,fixed ((smooth g.2).differentiableAt (by simp))]
  rfl

theorem first_at (p : Space X) : (H.shear u x).d p =
    -(H.lift (u.value,x) (q p • u.bend) + first H.lift u x p u.slope) := by
  change fderiv ℝ (H.horizontal u) (0,x) p = _
  have e := tangent_deriv u (0,x)
  unfold horizontal
  rw [fderiv_fun_neg,neg_apply,
    fderiv_clm_apply ((smooth g.2).differentiableAt (by simp)) e.differentiableAt,e.fderiv,
    add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,centre,Stroke.slope_zero]
  rfl

theorem second_at (p y : Space X) : (H.shear u x).dd p y =
    -(first H.lift u x p (q y • u.bend) +
      (first H.lift u x y (q p • u.bend) + second H.lift u x p y u.slope)) := by
  change fderiv ℝ (fderiv ℝ (H.horizontal u)) (0,x) p y = _
  have l := mixed_apply (smooth g.2) (tangent_smooth u).contDiffAt (tangent_deriv u) p y
  have k : fderiv ℝ (H.horizontal u) =
      -(fderiv ℝ (fun z => along H.lift u z (u.tangent z.1))) := by
    funext z
    exact fderiv_fun_neg
  rw [k,fderiv_neg,neg_apply,neg_apply,l,Stroke.slope_zero]
  rfl

theorem symmetric_shift : (H.shear u x).Sym := by
  intro p y
  exact (regular_horizontal g).isSymmSndFDerivAt (by simp) p y

end Sheet

end Ricci5.Pencil
