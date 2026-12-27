import Ricci5.KummerB3Commutator

/-! # Recovering the axial variation of the spatial Christoffel symbols -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}
open Ricci5.LocalMetric.OrthogonalSlice (Block strain fibreRicci)
variable {ℓ : ℝ} {m : Slice} {z : ℝ} {p : CoordinateSpace 4}

theorem dotted_symmetric (h : RegularAt f x) (i j k : D) :
    dotted f x i j k = dotted f x j i k :=
  partial_germ_eq ((smooth_product h).symm.mono fun _ r => r i j k) _

theorem nextS (h : Block f (fun _ => ℓ) x) (i j k : I) :
    next f x i.succ j k =
      ∑ l : I, (dotted f x i.succ j.succ l.succ*f x l.succ k.succ +
        dotted f x i.succ k.succ l.succ*f x j.succ l.succ) := by
  have v := commutation h.regular h.regular.smooth i.succ j.succ k.succ
  have e : (fun y => grad (product f) f y i.succ j.succ k.succ) =ᶠ[𝓝 x] fun _ => 0 :=
    h.near.mono fun _ b => by simp [dspace b]
  rw [partial_germ_eq e,partialDeriv_const,split_sum,h.reverse,h.cross.self_of_nhds,
    mul_zero,mul_zero,add_zero,zero_add] at v
  exact sub_eq_zero.mp v.symm

theorem metric_rate (h : Block f (fun _ => ℓ) x) (i j k : I) :
    next f x i.succ j k + next f x j.succ i k - next f x k.succ i j =
      2 * ∑ l : I, vertical (f x) k l * dotted f x i.succ j.succ l.succ := by
  rw [nextS h,nextS h,nextS h,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [dotted_symmetric h.regular k.succ i.succ,dotted_symmetric h.regular k.succ j.succ,
    dotted_symmetric h.regular j.succ i.succ,real_metric_symm h.regular.at_point l.succ k.succ,
    real_metric_symm h.regular.at_point l.succ j.succ]
  simp only [vertical,of_apply]
  ring

/-- Reading of the fibre metric and of the material strain and its
derivatives. The mixed second derivatives of h are never read twice. -/
structure Reads (m : Slice) (f : MetricField) (x : Space5) : Prop where
  block : Block f (fun _ => m.ℓ) x
  metric : vertical (f x) = m.γ
  axial : strain f x = m.S
  derivative : next f x = m.dS

namespace Reads
variable (q : Reads m f x)
include q

theorem ambient : f x = Tensor.block (m.ℓ^2) m.γ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [q.block.normal.self_of_nhds,block_00,sq]
  · exact q.block.cross.self_of_nhds _
  · exact q.block.reverse _
  · exact congrFun (congrFun q.metric _) _

theorem inverse : (f x)⁻¹ = m.dual := by
  have e : f x = m.base := q.ambient
  have v := right_inv q.block.regular
  rw [e] at v ⊢
  exact left_inv_eq_right_inv m.dual_mul v |>.symm

theorem christoffel_rate (i j k : I) :
    dotted f x i.succ j.succ k.succ = m.variation i j k := by
  let w : I → ℝ := fun l => dotted f x i.succ j.succ l.succ
  have e (l) : m.dS i.succ j l + m.dS j.succ i l - m.dS l.succ i j =
      2 * (m.γ *ᵥ w) l := by
    rw [← q.derivative,← q.metric]
    exact metric_rate q.block _ _ _
  symm
  calc
    _ = (m.b *ᵥ (m.γ *ᵥ w)) k := by
      rw [Slice.variation,Finset.sum_div]
      change _ = ∑ l, m.b k l * (m.γ *ᵥ w) l
      exact Finset.sum_congr rfl fun l _ => by rw [e]; ring
    _ = _ := by rw [Matrix.mulVec_mulVec,m.inverse,one_mulVec]

theorem mixed (i : I) (j k : D) :
    dotted f x i.succ j k = m.mixedEnd i j k := by
  cases j using Fin.cases <;> cases k using Fin.cases
  · simp [dotted,Slice.mixedEnd]
  · simp [dotted,Slice.mixedEnd]
  · simp [dotted,Slice.mixedEnd]
  · exact q.christoffel_rate _ _ _

end Reads

end Ricci5.Kummer.Projection.Tensor.Coordinate
