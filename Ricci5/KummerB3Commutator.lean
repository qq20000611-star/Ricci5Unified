import Ricci5.KummerB3ProductMetric

/-! # Commuting an axial and a fibre derivative in a transported chart -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}
open Ricci5.LocalMetric.OrthogonalSlice (Block strain fibreRicci)
variable {ℓ : ℝ} {m : Slice} {z : ℝ} {p : CoordinateSpace 4}

def dotted (f : MetricField) (x : Space5) (i j k : D) :=
  ∂ₓ (fun y => product f y i j k) 0 x

theorem commutation (h : RegularAt f x)
    (q : ∀ j k, ContDiffAt ℝ 2 (fun y => g y j k) x) (i j k : D) :
    ∂ₓ (fun y => grad (product f) g y i j k) 0 x =
    grad (product f) (matD g 0) x i j k -
      ∑ l, (dotted f x i j l*g x l k + dotted f x i k l*g x j l) := by
  let C := product f
  have r := smooth_product h
  have v (a b) := (q a b).differentiableAt (by norm_num)
  have s (l) := ((r.diff i j l).fun_mul (v l k)).fun_add ((r.diff i k l).fun_mul (v j l))
  have t := DifferentiableAt.fun_sum (u := Finset.univ) fun l _ => s l
  have e {u w : Space5 → ℝ} (du : DifferentiableAt ℝ u x) (dw : DifferentiableAt ℝ w x) :
      ∂ₓ (fun y => u y - w y) 0 x = ∂ₓ u 0 x - ∂ₓ w 0 x := by
    simp only [partialDeriv,fderiv_fun_sub du dw,_root_.sub_apply]
  have a {u w : Space5 → ℝ} (du : DifferentiableAt ℝ u x) (dw : DifferentiableAt ℝ w x) :
      ∂ₓ (fun y => u y + w y) 0 x = ∂ₓ u 0 x + ∂ₓ w 0 x := by
    simp only [partialDeriv,fderiv_fun_add du dw,_root_.add_apply]
  simp only [grad_apply,matD]
  rw [e (SpatialJet.partial_differentiable (q j k) i) t,partials_commute (q j k) 0 i,
    partial_sum_at (f := fun l y => product f y i j l * g y l k + product f y i k l * g y j l) s]
  simp_rw [a ((r.diff i j _).fun_mul (v _ k)) ((r.diff i k _).fun_mul (v j _)),
    partial_mul_at (r.diff _ _ _) (v _ _)]
  simp only [dotted,Finset.sum_add_distrib]
  ring

theorem hess_mixed (h : RegularAt f x)
    (q : ∀ j k, ContDiffAt ℝ 2 (fun y => g y j k) x) (i j k : D) :
    hess (product f) g x 0 i j k =
      hess (product f) g x i 0 j k -
      ∑ l, (dotted f x i j l*g x l k + dotted f x i k l*g x j l) := by
  have eq (y : Space5) : grad (product f) g y 0 = matD g 0 y := by
    ext u v
    simp [grad_apply,matD]
  simp only [hess,of_apply,product_0,product_1,zero_mul,zero_add,
    Finset.sum_const_zero,sub_zero,commutation h q,eq]
  rw [grad_apply]

end Ricci5.Kummer.Projection.Tensor.Coordinate
