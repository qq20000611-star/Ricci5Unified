import Ricci5.FibreGaugedFamily

/-! In local coordinates the trace of the Lie derivative is twice
the divergence. This identifies the correction to the volume density. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

open OrthogonalSlice (lieMetric fibreRicci)
variable {b W : CoordinateSpace d → CoordinateSpace d}

def vectorDiv (g : CoordinateSpace d → CoordinateMatrix d)
    (W : CoordinateSpace d → CoordinateSpace d) (q : CoordinateSpace d) :=
  ∑ i, (D (fun y => W y i) i q + ∑ k, Γ g q i i k*W q k)

theorem grad_as_vector (h : RegularAt g q)
    (a : ∀ i, DifferentiableAt ℝ (fun y => W y i) q) (i : Fin d) :
    (fun j => gradOne g (lowerField g W) q i j) =
      g q *ᵥ (fun l => D (fun y => W y l) i q + ∑ k, Γ g q l i k * W q k) := by
  funext j
  rw [grad_lower h a,Matrix.mulVec,dotProduct]
  simp only [← lower_gamma h.at_point,Finset.sum_mul,mul_add,Finset.mul_sum,
    mul_assoc,Finset.sum_add_distrib]
  rw [Finset.sum_comm,add_comm]

theorem trace_grad_one (h : RegularAt g q)
    (a : ∀ i, DifferentiableAt ℝ (fun y => W y i) q) :
    (∑ i, ∑ k, (g q)⁻¹ i k * gradOne g (lowerField g W) q i k) = vectorDiv g W q := by
  apply Finset.sum_congr rfl
  intro i _
  change ((g q)⁻¹ *ᵥ fun k => gradOne g (lowerField g W) q i k) i=_
  rw [grad_as_vector h a,mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr h.at_point.det_pos.ne'),one_mulVec]

theorem trace_lie (h : RegularAt g q)
    (r : ∀ i, DifferentiableAt ℝ (fun y => W y i) q) :
    Matrix.trace ((g q)⁻¹*(show CoordinateMatrix d from lieMetric g W q))=2*vectorDiv g W q := by
  rw [lie_eq h r]
  simp only [trace,diag_apply,Matrix.mul_apply,symGrad,mul_add,Finset.sum_add_distrib]
  rw [inverse_swap h (gradOne g (lowerField g W) q),trace_grad_one h r,two_mul]

theorem trace_mode {m : ℕ} {M : MetricFamily d m} {V : GaugeFamily d m}
    {p : CoordinateSpace m} (h : RegularAt (M p) q) (A : Fin m)
    (r : ∀ i, DifferentiableAt ℝ (fun y => V A p y i) q) :
    fibreTrace (M p) (modes M V A p) q =
      fibreTrace (M p) (variation M A p) q - 2*vectorDiv (M p) (V A p) q := by
  have e : modes M V A p q=variation M A p q -
      (show CoordinateMatrix d from lieMetric (M p) (V A p) q) := rfl
  rw [fibreTrace,e,mul_sub,trace_sub,trace_lie h r]
  rfl

end Ricci5.LocalMetric.ShiftedSlice
