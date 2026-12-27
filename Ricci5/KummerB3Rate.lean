import Ricci5.KummerB3Partial

/-! # The two covariant derivative formulas for the Ricci and Lie terms -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}
variable {C : Connection}

theorem diff_grad (C : Connection) (g : MetricField) (x : Space5) (a : D) :
    diff₁ (grad C g) x a =
    fun i => hess C g x a i + twist (conn (C x) a) (grad C g x) i := by
  funext i
  ext j k
  simp [diff₁,hess,twist,conn]

def excess (C : Connection) (g : MetricField) : Connection :=
  fun y => gamma (g y)⁻¹ (grad C g y)

def change (C : Connection) (g : MetricField) (x : Space5) :=
  changeD (g x)⁻¹ (grad C g x) (hess C g x)

theorem gamma_rate (h : RegularAt g x) (r : Smooth C x) (a i j k : D) :
    ∂ₓ (fun y => excess C g y i j k) a x = change C g x a i j k +
      ∑ l, (C x a i l * excess C g x l j k + C x a j l * excess C g x i l k -
        C x a l k * excess C g x i j l) := by
  unfold excess change changeD
  rw [rate_gamma (inv_diff h) (grad_diff h r),partial_inverse h C,diff_grad,gamma_sub,gamma_add]
  have e := gamma_twist (g x)⁻¹ (conn (C x) a) (grad C g x) i j k
  simp only [contra,conn,of_apply] at e
  simp only [conn]
  linarith only [e]

def loweredV (C : Connection) (g : MetricField) (y : Space5) :=
  deturck (g y)⁻¹ (grad C g y)

theorem deturck_rate (h : RegularAt g x) (r : Smooth C x) (a j : D) :
    ∂ₓ (fun y => loweredV C g y j) a x =
      deturckD (g x)⁻¹ (grad C g x) (hess C g x) a j +
      ∑ l, C x a j l * loweredV C g x l := by
  unfold loweredV deturckD
  rw [rate_deturck (inv_diff h) (grad_diff h r),partial_inverse h C,diff_grad,deturck_sub,deturck_add]
  have e := deturck_twist (g x)⁻¹ (conn (C x) a) (grad C g x) j
  simp only [contra,conn,of_apply] at e
  simp only [conn]
  linarith only [e]

end Ricci5.Kummer.Projection.Tensor.Coordinate
