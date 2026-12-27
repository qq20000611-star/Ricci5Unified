import Ricci5.KummerB3Twice

/-! # The four input slots suffice for the full second spatial jet -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}
open Ricci5.LocalMetric.OrthogonalSlice (Block strain fibreRicci)
variable {ℓ : ℝ} {m : Slice} {z : ℝ} {p : CoordinateSpace 4}

/-- Covariant values, first derivatives, ∇_i∇_a and D_z². In particular
the slots with outer derivative D_z and inner derivative ∇_i are absent. -/
structure Jets (f g : MetricField) (x : Space5) (v : Field) : Prop where
  value : delta f g x = v.h
  first : grad (product f) (delta f g) x = v.d
  space : ∀ i : I, hess (product f) (delta f g) x i.succ = v.dd i
  axial : hess (product f) (delta f g) x 0 0 = v.zz

namespace Jets
variable {v : Field} (r : Jets f g x v) (b : Reads m f x) (h : RegularAt g x)

theorem regular (hf : RegularAt f x) (hg : RegularAt g x) (i j) :
    ContDiffAt ℝ 2 (fun y => delta f g y i j) x :=
  (hg.smooth i j).sub (hf.smooth i j)

include r b h in
theorem second : hess (product f) (delta f g) x = v.second m := by
  funext a i
  ext j k
  cases a using Fin.cases with
  | succ a => simp [r.space,Field.second,Field.ordered,Field.commuted]
  | zero =>
    cases i using Fin.cases with
    | zero => simp [r.axial,Field.second,Field.ordered,Field.commuted]
    | succ i =>
      rw [hess_mixed b.block.regular (regular b.block.regular h),r.space,r.value]
      simp [b.mixed,Field.second,Field.ordered,Field.commuted,sub_eq_add_neg]

include r b in
theorem covariant_once : grad (LC f) (delta f g) x = v.first m := by
  rw [convert_grad b.block.regular (smooth_product b.block.regular).symm.self_of_nhds,
    r.first,r.value,b.first]
  rfl

include r b h in
theorem covariant_twice : hess (LC f) (delta f g) x = v.covariant m := by
  funext a i
  ext j k
  rw [convert_hess b.block.regular (smooth_product b.block.regular) (regular b.block.regular h),
    r.second b h,b.first,b.second,r.value,r.first,r.covariant_once b,v.product_rule]
  simp only [slots,twist,conn,Pi.add_apply,Matrix.add_apply,Pi.sub_apply,Matrix.sub_apply,
    of_apply,Finset.sum_add_distrib]
  ring

end Jets

end Ricci5.Kummer.Projection.Tensor.Coordinate
