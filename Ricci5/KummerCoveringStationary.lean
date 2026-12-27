import Ricci5.KummerCoveringFrozenPlane

/-! # The signed radial estimate at every point of the stationary unit cap -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm
open Kummer.Residual
open Canvas (Room frame)
open ALE (Spin)
open Pencil (Sheet Stroke Input data)
open CovariantScalar (lap hess0)
variable {ξ : Spin} {H : Sheet C2} {x : C2} {p : Room}
    {F : Spin × C2 → ℝ} {g : C2 → Form C2} {B : C2 → Sharp C2} {f : C2 → ℝ}

open BoltFrame (encode)
open Spatial (standard)

variable [FlatShape]

theorem plane_regular (h : Mark.Band ξ) (x : C2) :
    Regular (Mark.affine ξ) (fun y => (Mark.affine ξ y).inverse) x where
  smooth := (Mark.affine_smooth (p₀:=x) (f:=fun _ => ξ) (A:=id) h contDiffAt_const
    contDiffAt_id).of_le (by simp)
  dual := Eventually.of_forall fun y => Pencil.Positive.dual (h.affine_positive y)
  sym := Eventually.of_forall fun y => Mark.affine_symm ξ y
  pos := h.affine_positive x

theorem stationary (h : Mark.Band ξ) (l : PeriodFrame.magnitude ξ = (1:ℝ)^2)
    (d : Bool) (x : C2) :
    price (Meridian.patch d) radial (ξ,0,0,0) x 0 ≤ -(3 / radial (ξ,x)) := by
  let a := Relabel.moved encode.symm (standard 4)
  have e : (fun y => radial (ξ,y)) = Barrier.radius 1 := by
    funext y
    rw [radial_eq,Mark.scale,l,one_pow,Real.sqrt_one]
  have k : ContDiff ℝ 2 (fun y => radial (ξ,y)) := e.symm ▸ Barrier.radius_smooth one_pos
  have r := plane_regular h
  have p := price_lap a (Meridian.patch d) ξ r radial k x
  rw [e] at p
  have j := plane_lap r (Barrier.radius_smooth one_pos) _ _ (encode x)
    (BoltFrame.metric_regular h _) (Relabel.carries (A:=encode.symm) (r _).smooth)
  rw [encode.symm_apply_apply] at j
  have u := lower_unit h l (standard 4) (encode x)
  rw [show heightUnit (encode x) = radial (ξ,x) by
    rw [heightUnit,Function.comp_apply,encode.symm_apply_apply,←e]] at u
  exact p.trans_le (neg_le_neg (u.trans_eq j))

end Ricci5.Covering
