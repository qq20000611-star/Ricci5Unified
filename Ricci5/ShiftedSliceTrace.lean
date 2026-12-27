import Ricci5.ShiftedSliceMatrix

/-! The variation of the trace includes the inverse metric term.
The resulting identity does not require a trace-free strain. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

def sizeSq (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (x : CoordinateSpace (d+1)) :=
  trace ((tangents (g x))⁻¹ * square g x)

theorem trace_raised_derivative (h : RegularAt g x) :
    trace (directional g (raised g) x)=advance g (fun y => trace (raised g y)) x := by
  simp only [trace,diag_apply]
  rw [advance_sum (F:=fun k y => raised g y k k) (fun k => raised_diff h k k)]
  rfl

theorem trace_material (h : RegularAt g (insertSlice z p)) :
    let x := insertSlice z p
    trace ((tangents (g x))⁻¹ * materialMatrix g (S g) x) =
      sizeSq g x + advance g (fun y => trace (raised g y)) x := by
  dsimp only
  rw [material_strain h,mul_add,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (tangents_posDef h.at_point).det_pos.ne'),one_mul,
    trace_add,trace_sub,trace_add,trace_raised_derivative h,trace_mul_comm (raised g _)]
  unfold sizeSq
  ring

theorem trace_material_sum (h : RegularAt g (insertSlice z p)) :
    let x := insertSlice z p
    ∑ i, ∑ k, (tangents (g x))⁻¹ i k * material g (S g) x k i =
      sizeSq g x + advance g (fun y => trace (raised g y)) x :=
  trace_material h

theorem trace_advance_zero (a : ∀ᶠ y in 𝓝 x, trace (raised g y)=0) :
    advance g (fun y => trace (raised g y)) x=0 := by
  rw [advance_congr (v:=fun _ => 0) a]
  simp [advance]

def fibreLaplace (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (z : ℝ) (p : CoordinateSpace d) (f : CoordinateSpace d → ℝ) :=
  ∑ i, ∑ k, (induced g z p)⁻¹ i k * OrthogonalSlice.hessian (induced g z) f p k i

theorem normal_ricci (h : RegularAt g (insertSlice z p)) :
    let x := insertSlice z p
    let N := depth g x
    normalNormal g x =
      -advance g (fun y => trace (raised g y)) x / 2 - sizeSq g x / 4 +
      advance g (depth g) x * trace (raised g x) / (2 * N) -
      N * fibreLaplace g z p (fun y => depth g (insertSlice z y)) := by
  dsimp only
  let x := insertSlice z p
  let A := (tangents (g x))⁻¹
  let n := depth g x
  have pos : 0<n := lapse_pos h.at_point
  have c (i k : Fin d) :
      n^2*(A i k*transverse g x k i) =
        -(A i k * material g (S g) x k i)/2 + (A i k * square g x k i)/4 +
        advance g (depth g) x*(A i k*S g x k i)/(2*n) -
        n*(A i k*OrthogonalSlice.hessian (induced g z) (fun y => depth g (insertSlice z y)) p k i)
        := by
    rw [transverse_formula h]
    change 0 < depth g (insertSlice z p) at pos
    unfold n x
    field_simp
    ring
  have t : ∑ i, ∑ k, A i k*material g (S g) x k i =
      sizeSq g x+advance g (fun y => trace (raised g y)) x := trace_material_sum h
  have v : ∑ i, ∑ k, A i k*square g x k i=sizeSq g x := rfl
  have w : ∑ i, ∑ k, A i k*S g x k i=trace (raised g x) := rfl
  rw [normal_normal_eq h]
  change n^2*(∑ i, ∑ k, A i k * transverse g x k i) = _
  have rearr : n^2*(∑ i, ∑ k, A i k * transverse g x k i) =
      ∑ i, ∑ k, n^2 * (A i k * transverse g x k i) := by simp only [Finset.mul_sum]
  rw [rearr]
  simp only [c,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_neg_distrib,← Finset.mul_sum,t,v,w]
  unfold fibreLaplace induced
  unfold A n x
  ring

end Ricci5.LocalMetric.ShiftedSlice
