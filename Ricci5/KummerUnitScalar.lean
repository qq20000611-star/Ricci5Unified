import Ricci5.ShiftedSliceFamily

/-! Exact unit-lapse scalar identity before imposing any trace or Ricci conditions. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
open OrthogonalSlice (fibreRicci lieMetric tangential)
set_option maxHeartbeats 2500000

def verticalScalar (m : CoordinateSpace 4 → CoordinateMatrix 4) (p : CoordinateSpace 4) :=
  ∑ i, ∑ j, (m p)⁻¹ i j * fibreRicci m p j i

variable {g : Space5 → MetricMatrix} {z : ℝ} {p : CoordinateSpace 4}

theorem unit_normal (h : RegularAt g (insertSlice z p))
    (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth g y=1) :
    let x := insertSlice z p
    normalNormal g x = -advance g (fun y => trace (raised g y)) x / 2 - sizeSq g x / 4 := by
  dsimp only
  rw [normal_ricci h,const_advance e]
  simp [fibreLaplace,const_lapse_hessian e]

theorem unit_horizontal (h : RegularAt g (insertSlice z p))
    (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth g y=1) (i j : Fin 4) :
    let x := insertSlice z p
    2*ricci g x i.succ j.succ =
      2*fibreRicci (induced g z) p i j + square g x i j - material g (S g) x i j -
        trace (raised g x) / 2 * S g x i j := by
  dsimp only
  rw [ricci_five h,e.self_of_nhds,const_lapse_hessian e,const_advance e]
  ring

theorem unit_scalar (h : RegularAt g (insertSlice z p))
    (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth g y=1) :
    let x := insertSlice z p
    scalar g x = verticalScalar (induced g z) p -
      advance g (fun y => trace (raised g y)) x - sizeSq g x/4 - trace (raised g x)^2/4 := by
  dsimp only
  rw [split_scalar h,unit_normal h e,e.self_of_nhds]
  let x := insertSlice z p
  let A := (tangents (g x))⁻¹
  have sw : ∀ i j, A i j = A j i := real_metric_symm (tangents_posDef h.at_point).inv
  have b (i j : Fin 4) :
      2*(A j i*ricci g x j.succ i.succ) =
      2*(A i j * fibreRicci (induced g z) p j i) + A i j*square g x j i -
      A i j*material g (S g) x j i - trace (raised g x)/2*(A i j*S g x j i) := by
    rw [sw j i,mul_left_comm,unit_horizontal h e j i]
    ring
  have sum : 2*(∑ i, ∑ j, A j i*ricci g x j.succ i.succ) =
      2*verticalScalar (induced g z) p + sizeSq g x -
      (sizeSq g x + advance g (fun y => trace (raised g y)) x) -
      trace (raised g x)/2 * trace (raised g x) := by
    have a : ∑ i, ∑ j, A i j*material g (S g) x j i =
      sizeSq g x + advance g (fun y => trace (raised g y)) x := trace_material_sum h
    have c : ∑ i, ∑ j, A i j*square g x j i = sizeSq g x := rfl
    have d : ∑ i, ∑ j, A i j*S g x j i = trace (raised g x) := rfl
    simp only [Finset.mul_sum,b,Finset.sum_sub_distrib,Finset.sum_add_distrib,a,c]
    rw [← d]
    simp only [Finset.mul_sum,verticalScalar]
    rfl
  dsimp only [x,A] at sum
  linarith

end Ricci5.LocalMetric.ShiftedSlice
