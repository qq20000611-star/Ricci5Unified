import Ricci5.KummerB3RicciChange
import Ricci5.ConnectionChange
import Ricci5.FibreLieDerivative

/-! # Connection differences in the original five-dimensional coordinate calculus -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}

abbrev Connection := Space5 → Conn D

/-- The upper index is last. -/
def LC (g : MetricField) : Connection := fun y i j k => christoffel g y k i j

structure Smooth (C : Connection) (x : Space5) : Prop where
  symm : ∀ᶠ y in 𝓝 x, ∀ i j k, C y i j k = C y j i k
  diff : ∀ i j k, DifferentiableAt ℝ (fun y => C y i j k) x

theorem smooth_lc (h : RegularAt g x) : Smooth (LC g) x :=
  ⟨h.near.mono (fun _ r i j k => christoffel_symm r k i j),
    fun i j k => gamma_diff h k i j⟩

def conn (c : Conn D) (a : D) : Five := .of fun k j => c a j k

def grad (C : Connection) (g : MetricField) (x : Space5) : First D :=
  fun a => matD g a x - ((conn (C x) a)ᵀ * g x + g x * conn (C x) a)

def hess (C : Connection) (g : MetricField) (x : Space5) : Second D :=
  fun a b => .of fun i j =>
    ∂ₓ (fun y => grad C g y b i j) a x -
    ∑ k, (C x a b k * grad C g x k i j +
      C x a i k * grad C g x b k j + C x a j k * grad C g x b i k)

variable {C : Connection}

theorem grad_apply (C : Connection) (g : MetricField) (x : Space5) (a i j : D) :
    grad C g x a i j = ∂ₓ (fun y => g y i j) a x -
      ∑ k, (C x a i k * g x k j + C x a j k * g x i k) := by
  simp only [grad,conn,matD,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,
    Matrix.transpose_apply,of_apply,Finset.sum_add_distrib,mul_comm (C x a j _)]

theorem metric_diff (h : RegularAt g x) : EntryDiff g x :=
  fun i j => (h.smooth i j).differentiableAt (by norm_num)

theorem inv_diff (h : RegularAt g x) : EntryDiff (fun y => (g y)⁻¹) x :=
  fun i j => (FirstJetLimit.inv_entry h.constantJets.entries h.at_point.det_pos.ne' i j).limit_diff

theorem grad_diff (h : RegularAt g x) (r : Smooth C x) (a i j : D) :
    DifferentiableAt ℝ (fun y => grad C g y a i j) x := by
  simp_rw [grad_apply]
  apply (SpatialJet.partial_differentiable (h.smooth i j) a).sub
  exact DifferentiableAt.fun_sum fun k _ =>
    ((r.diff _ _ _).mul (metric_diff h _ _)).add ((r.diff _ _ _).mul (metric_diff h _ _))

theorem left_inv (h : RegularAt g x) : (g x)⁻¹ * g x = 1 :=
  (g x).nonsing_inv_mul (isUnit_iff_ne_zero.mpr h.at_point.det_pos.ne')

theorem right_inv (h : RegularAt g x) : g x * (g x)⁻¹ = 1 := mul_eq_one_comm.mp (left_inv h)

theorem inv_derivative (h : RegularAt g x) (a : D) :
    matD (fun y => (g y)⁻¹) a x = -((g x)⁻¹ * matD g a x * (g x)⁻¹) := by
  have e := matD_congr (A := fun y => (g y)⁻¹ * g y) (B := fun _ => 1)
    (h.near.mono fun _ r => left_inv r) a
  rw [matD_mul (inv_diff h) (metric_diff h),
    show matD (fun _ => 1) a x = 0 from by ext; simp [matD]] at e
  have u := congrArg (· * (g x)⁻¹) e
  rw [Matrix.add_mul,Matrix.mul_assoc _ (g x),right_inv h,Matrix.mul_one,Matrix.zero_mul] at u
  exact eq_neg_of_add_eq_zero_left u

theorem partial_inverse (h : RegularAt g x) (C : Connection) (a : D) :
    matD (fun y => (g y)⁻¹) a x =
      inverseD (g x)⁻¹ (grad C g x) a -
       (conn (C x) a * (g x)⁻¹ + (g x)⁻¹ * (conn (C x) a)ᵀ) := by
  simp only [inv_derivative h,inverseD,grad,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,left_inv h,Matrix.one_mul,
    Matrix.mul_assoc ((g x)⁻¹ * (conn (C x) a)ᵀ) (g x),right_inv h,Matrix.mul_one]
  abel

end Ricci5.Kummer.Projection.Tensor.Coordinate
