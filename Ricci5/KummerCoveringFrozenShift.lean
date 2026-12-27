import Ricci5.KummerCoveringPrice
import Ricci5.KummerCovariantScalarSlopes

/-! # Vanishing shear for a frozen phase -/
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

theorem unshift (G : Jet Room) : (0 : Shift C2).coord G = G := by
  have b (x y : Room) : (0 : Shift C2).raw.B x y = 0 := by simp [Shift.raw_B,Shift.d]
  have c (x y z : Room) : (0 : Shift C2).raw.C x y z = 0 := by simp [Shift.raw_C,Shift.dd]
  have a : (0 : Shift C2).raw.A = ContinuousLinearMap.id ℝ Room := shear_zero
  apply jet_ext
  · simp [Shift.coord,LinearJet.act_val,a]
  · simp [Shift.coord,LinearJet.act_d,a,b]
  simp [Shift.coord,LinearJet.act_dd,a,b,c]

theorem unshift_inv (D : Sharp Room) : (0 : Shift C2).sharp D = D := by
  have a : (0 : Shift C2).J = ContinuousLinearEquiv.refl ℝ Room := by
    ext x
    all_goals simp [Shift.J,transport_apply,Shift.β]
  rw [Shift.sharp,a]
  rfl

def frozen (ξ : Spin) : Stroke := (ξ,0,0,0)

theorem frozen_shift (H : Sheet C2) (ξ : Spin) (x : C2) :
    H.shear (frozen ξ) x = 0 := by
  have e : H.horizontal (frozen ξ) = fun _ => 0 := by
    funext y
    simp [Pencil.Sheet.horizontal,Stroke.tangent,frozen,Stroke.slope,Stroke.bend]
  rw [Pencil.Sheet.shear,e]
  simp [Foliation.drift]

theorem frozen_static (H : Sheet C2) (ξ : Spin) (x : C2) :
    H.advect (frozen ξ) x = 0 := by
  simp [Pencil.Sheet.advect,Pencil.Sheet.generator,frozen,Stroke.speed]

theorem frozen_value {E : Type*} (F : Spin × C2 → E) (ξ : Spin) :
    Pencil.along F (frozen ξ) = (fun x => F (ξ,x)) ∘ v := by
  funext y
  simp [Pencil.along,frozen,Stroke.curve,Stroke.slope,Stroke.bend,Stroke.value]
  rfl

end Ricci5.Covering
