import Ricci5.KummerB3AxialSlots

/-! # Identifying the background curvature and both connection jets -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}
open Ricci5.LocalMetric.OrthogonalSlice (Block strain fibreRicci)
variable {ℓ : ℝ} {m : Slice} {z : ℝ} {p : CoordinateSpace 4}

namespace Reads
variable (q : Reads m f x)
include q

theorem sym_dS (a : D) : (m.dS a)ᵀ = m.dS a := by
  rw [← q.derivative]
  ext i j
  have d := q.block.near
  have e : (fun y => matD f 0 y j.succ i.succ) =ᶠ[𝓝 x]
      fun y => matD f 0 y i.succ j.succ := d.mono fun _ h => h.strain_symm _ _
  have s u v : matD f 0 x u v = matD f 0 x v u :=
    partial_germ_eq (q.block.regular.positive.mono fun _ t => real_metric_symm t u v) _
  simp only [next,vertical,transpose_apply,of_apply,grad_apply,partial_germ_eq e]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [s k i.succ,s k j.succ,add_comm]

theorem first : excess (product f) f x = m.C := by
  rw [excess,product_grad q.block,q.axial,q.inverse,Slice.dual,axial_connection _ _ _ m.symS]
  rfl

theorem second : change (product f) f x = m.dC := by
  rw [change,product_grad q.block,product_hess q.block,q.axial,q.inverse,q.derivative]
  exact axial_change m q.sym_dS

theorem lc (i j k) : LC f x i j k = product f x i j k + m.C i j k := by
  rw [← q.first]
  exact lc_sum q.block.regular (smooth_product q.block.regular) _ _ _

omit q in
theorem ricci (q : Reads m f (insertSlice z p))
    (flat : ∀ i j, fibreRicci (induced f z) p i j = 0) (i j : I) :
    LocalMetric.ricci f (insertSlice z p) i.succ j.succ =
      ricciChange m.C m.dC i.succ j.succ := by
  have h := q.block.regular
  rw [ricci_eq h (smooth_product h),q.first,q.second,product_ricci q.block,flat,zero_add]

end Reads

end Ricci5.Kummer.Projection.Tensor.Coordinate
