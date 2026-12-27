import Ricci5.KummerB3Product

/-! # Derivatives of a block metric in the product connection -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}
open Ricci5.LocalMetric.OrthogonalSlice (Block strain fibreRicci)
variable {ℓ : ℝ} {m : Slice} {z : ℝ} {p : CoordinateSpace 4}

def axial (q : Mat) : First D := Fin.cases (block 0 q) (fun _ => 0)

theorem dtime (f : MetricField) (x : Space5) :
    grad (product f) f x 0 = matD f 0 x := by
  ext i j
  simp [grad_apply,matD]

theorem dspace (h : Block f (fun _ => ℓ) x) (a : I) :
    grad (product f) f x a.succ = 0 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [grad_apply,h.normal_d]
  · simp [grad_apply,h.cross_d,split_sum,h.cross.self_of_nhds]
  · simp [grad_apply,h.reverse_d,split_sum,h.reverse]
  · rename_i i j
    have v := congrFun (congrFun (congrFun (grad_lc h.regular) a.succ) i.succ) j.succ
    simpa only [grad_apply,split_sum,h.reverse,h.cross.self_of_nhds,mul_zero,add_zero,zero_add,
      LC,product_2,product_h] using! v

theorem product_grad (h : Block f (fun _ => ℓ) x) :
    grad (product f) f x = axial (strain f x) := by
  funext a
  cases a using Fin.cases with
  | zero =>
    rw [dtime]
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [axial,matD,h.normal_d,h.cross_d,h.reverse_d,strain]
  | succ a => exact dspace h a

/-- The whole second derivative is specified by the first material
and transverse derivatives of S. -/
def next (f : MetricField) (x : Space5) (a : D) : Mat :=
  vertical (grad (product f) (matD f 0) x a)

theorem hess_zero (h : Block f (fun _ => ℓ) x) (a : D) :
    hess (product f) f x a 0 = block 0 (next f x a) := by
  have eq : (fun y => matD f 0 y) =ᶠ[𝓝 x] fun y => block 0 (strain f y) :=
    h.near.mono fun y b => (dtime f y).symm.trans (congrFun (product_grad b) 0)
  have z : matD f 0 x = block 0 (strain f x) := eq.self_of_nhds
  ext i j
  simp only [hess,dtime,of_apply,product_1,zero_mul,zero_add]
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [partial_germ_eq (f := fun y => matD f 0 y 0 0) (h := fun _ => 0)
      (eq.mono fun y e => by simp [e])]
    simp
  · rename_i j
    rw [partial_germ_eq (f := fun y => matD f 0 y 0 j.succ) (h := fun _ => 0)
      (eq.mono fun y e => by simp [e])]
    simp [z,split_sum]
  · rename_i i
    rw [partial_germ_eq (f := fun y => matD f 0 y i.succ 0) (h := fun _ => 0)
      (eq.mono fun y e => by simp [e])]
    simp [z,split_sum]
  · simp [next,vertical,grad_apply]

theorem product_hess (h : Block f (fun _ => ℓ) x) :
    hess (product f) f x = fun a => axial (next f x a) := by
  funext a b
  cases b using Fin.cases with
  | zero => exact hess_zero h _
  | succ b =>
    ext i j
    have e : (fun y => grad (product f) f y b.succ i j) =ᶠ[𝓝 x] fun _ => 0 :=
      h.near.mono (fun y t => by simp [dspace t])
    simp only [hess,of_apply,partial_germ_eq e,partialDeriv_const,dspace h,axial,Fin.cases_succ]
    simp [split_sum,product_grad h,axial]

end Ricci5.Kummer.Projection.Tensor.Coordinate
