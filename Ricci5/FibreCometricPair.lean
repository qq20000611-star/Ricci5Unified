import Ricci5.FibreTraceDerivative

/-! The product rule for the cometric. The derivative of the inverse
Gram matrix is accounted for by differentiating a tensor trace. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

namespace Bochner
variable {b c : CoordinateSpace d → CoordinateSpace d}

def contract (H : CoordinateMatrix d) (u v : CoordinateSpace d) : ℝ :=
  ∑ j, ∑ k, H j k * (u j * v k)

def pair (g : CoordinateSpace d → CoordinateMatrix d)
    (b c : CoordinateSpace d → CoordinateSpace d) (x : CoordinateSpace d) :=
  contract (g x)⁻¹ (b x) (c x)

def outer (b c : CoordinateSpace d → CoordinateSpace d)
    (x : CoordinateSpace d) : CoordinateMatrix d := fun i j => b x i * c x j

theorem contract_dot (H : CoordinateMatrix d) (u v : CoordinateSpace d) :
    contract H u v = u ⬝ᵥ (H *ᵥ v) := by
  simp only [contract,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem contract_swap (h : RegularAt g q) (u v : CoordinateSpace d) :
    contract (g q)⁻¹ u v=contract (g q)⁻¹ v u := by
  unfold contract
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [real_metric_symm h.at_point.inv k j,mul_comm (u k)]

theorem pair_trace (h : RegularAt g q) :
    pair g b c q=fibreTrace g (outer b c) q := by
  rw [pair,contract_swap h]
  simp only [contract,fibreTrace,trace,diag_apply,Matrix.mul_apply,outer]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm (c q j)]

theorem outer_diff (a : ∀ j, DifferentiableAt ℝ (fun y => b y j) q)
    (r : ∀ j, DifferentiableAt ℝ (fun y => c y j) q) (i j : Fin d) :
    DifferentiableAt ℝ (fun y => outer b c y i j) q := (a i).mul (r j)

theorem nabla_outer (a : ∀ j, DifferentiableAt ℝ (fun y => b y j) q)
    (r : ∀ j, DifferentiableAt ℝ (fun y => c y j) q) (i j k : Fin d) :
    nablaTensor g (outer b c) q i j k =
      gradOne g b q i j * c q k + b q j * gradOne g c q i k := by
  simp only [nablaTensor,outer,partial_mul_at (a j) (r k),gradOne,connOne,
    sub_mul,mul_sub,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  have e : (∑ l, Γ g q l i k * (b q j * c q l)) =
      ∑ l, b q j * (Γ g q l i k * c q l) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

theorem pair_grad (h : RegularAt g q) (a : ∀ j, DifferentiableAt ℝ (fun y => b y j) q)
    (r : ∀ j, DifferentiableAt ℝ (fun y => c y j) q) (i : Fin d) :
    D (pair g b c) i q = contract (g q)⁻¹ (gradOne g b q i) (c q) +
      contract (g q)⁻¹ (b q) (gradOne g c q i) := by
  have e : pair g b c =ᶠ[𝓝 q] fibreTrace g (outer b c) := h.near.mono fun _ k => pair_trace k
  rw [partial_germ_eq e,trace_d h (outer_diff a r)]
  simp only [nabla_outer a r,contract,mul_add,Finset.sum_add_distrib]

theorem sq_grad (h : RegularAt g q) (a : ∀ j, DifferentiableAt ℝ (fun y => b y j) q)
    (i : Fin d) :
    D (pair g b b) i q = 2*contract (g q)⁻¹ (gradOne g b q i) (b q) := by
  rw [pair_grad h a a,contract_swap h (b q),two_mul]

end Bochner
end Ricci5.LocalMetric.ShiftedSlice
