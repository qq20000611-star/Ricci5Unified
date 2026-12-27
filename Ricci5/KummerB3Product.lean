import Ricci5.KummerB3Modified

/-! # Product comparison connection in a transported axial chart -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}
open Ricci5.LocalMetric.OrthogonalSlice (Block strain fibreRicci)
variable {ℓ : ℝ} {m : Slice} {z : ℝ} {p : CoordinateSpace 4}

/-- The vertical Levi-Civita connection with all other coefficients zero. -/
def product (f : MetricField) : Connection := fun y =>
  Fin.cases 0 (fun i => Fin.cases 0 (fun j => Fin.cases 0
    (fun k => christoffel f y k.succ i.succ j.succ)))

@[simp] theorem product_0 (f : MetricField) (x : Space5) (i j : D) :
    product f x 0 i j = 0 := rfl
@[simp] theorem product_1 (f : MetricField) (x : Space5) (i j : D) :
    product f x i 0 j = 0 := by cases i using Fin.cases <;> rfl
@[simp] theorem product_2 (f : MetricField) (x : Space5) (i j : D) :
    product f x i j 0 = 0 := by cases i using Fin.cases <;> cases j using Fin.cases <;> rfl
@[simp] theorem product_h (f : MetricField) (x : Space5) (i j k : I) :
    product f x i.succ j.succ k.succ = christoffel f x k.succ i.succ j.succ := rfl

theorem smooth_product (h : RegularAt f x) : Smooth (product f) x := by
  constructor
  · filter_upwards [h.near] with y r
    intro i j k
    cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
      simp only [product_0,product_1,product_2,product_h]
    exact christoffel_symm r _ _ _
  · intro i j k
    cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
      simp only [product_0,product_1,product_2,product_h] <;>
      first | exact differentiableAt_const _ | exact gamma_diff h _ _ _

theorem sym₄ {q : CoordinateSpace 4 → Mat} (h : RegularAt q p) (k i j : I) :
    christoffel q p k i j = christoffel q p k j i := by
  have e : (fun l => firstKind q p l i j) = (fun l => firstKind q p l j i) :=
    funext fun l => firstKind_symmetric h l i j
  exact congrFun ((gamma_vec q p i j).trans
    ((congrArg ((q p)⁻¹ *ᵥ ·) e).trans (gamma_vec q p j i).symm)) k

theorem product_ricci (h : Block f (fun _ => ℓ) (insertSlice z p)) (i j : I) :
    contraction (product f) (insertSlice z p) i.succ j.succ = fibreRicci (induced f z) p i j := by
  rw [contraction,split_sum]
  have s := h.regular.induced
  simp only [curvature,product_2,product_1,partialDeriv_const,
    zero_mul,mul_zero,sub_self,Finset.sum_const_zero,zero_add,product_h]
  apply Finset.sum_congr rfl
  intro k _
  rw [riemann,split_sum]
  simp only [product_2,product_1,product_h,zero_mul,sub_self,zero_add,h.fibre_d,h.fibre]
  rw [partial_germ_eq (s.near.mono fun _ q => sym₄ q k i j),
    partial_germ_eq (s.near.mono fun _ q => sym₄ q k i k)]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by
    rw [sym₄ s l i k,sym₄ s l i j]; ring

end Ricci5.Kummer.Projection.Tensor.Coordinate
