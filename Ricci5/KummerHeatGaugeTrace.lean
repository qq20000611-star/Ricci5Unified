import Ricci5.KummerHeatGaugeCommute

/-! # The connection trace and the rough Laplacian on coordinate one-forms -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.HeatGauge

open LocalMetric LocalMetric.ShiftedSlice
open LocalMetric.ShiftedSlice.Bochner
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
variable {g : Space5 → MetricMatrix} {x : Space5} {p v : Space5} {i j k : Index5}

def W (g : Space5 → MetricMatrix) (x : Space5) (l : Index5) :=
  ∑ i, ∑ k, (g x)⁻¹ i k * Γ g x l k i

theorem trace_H (g : Space5 → MetricMatrix) (p x : Space5) :
    fibreTrace g (H g p) x = ∑ l, (-p l) * W g x l := by
  simp only [fibreTrace,trace,diag_apply,Matrix.mul_apply,H_eq,W,mul_neg,neg_mul,Finset.mul_sum,Finset.sum_neg_distrib]
  congr 1
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem W_diff (h : RegularAt g x) (i : Index5) :
    DifferentiableAt ℝ (fun y => W g y i) x := by
  have a : (fun y => W g y i) = -fibreTrace g (H g (Pi.single i 1)) := by
    funext y; simp [trace_H,Pi.single_apply]
  rw [a]
  exact (trace_diff h (T:=H g (Pi.single i 1))
    (grad_diff h (b:=fun _ => Pi.single i 1) (fun _ => contDiffAt_const))).neg

theorem trace_dH (h : RegularAt g x) (p : Space5) (j : Index5) :
    (∑ i, ∑ k, (g x)⁻¹ i k * nablaTensor g (H g p) x j i k) =
      -(∑ l, p l * ∂₀ (fun y => W g y l) j x) := by
  have v i k : DifferentiableAt ℝ (fun y => H g p y i k) x :=
    grad_diff h (b:=fun _ => p) (fun _ => contDiffAt_const) i k
  rw [←trace_d (T:=H g p) h v j,show fibreTrace g (H g p) =
      (fun y => ∑ l, (-p l)*W g y l) from funext (trace_H g p)]
  rw [partial_sum_at (f:=fun l y => (-p l)*W g y l)
    (fun l => (W_diff h l).const_mul _)]
  simp only [partial_scale]
  simp only [neg_mul,Finset.sum_neg_distrib]

theorem rough_eq (h : RegularAt g x) (p : Space5) (j : Index5) :
    roughOne g (fun _ => p) x j =
      (∑ t, ricci g x t j * ((g x)⁻¹ *ᵥ p) t) -
      ∑ l, p l * ∂₀ (fun y => W g y l) j x := by
  have e := commute h p j
  simp only [mul_sub,Finset.sum_sub_distrib,trace_dH h p j] at e
  rw [←e]
  change (∑ i, ∑ k, (g x)⁻¹ i k * nablaTensor g (H g p) x i k j) = _
  simp only [fun i k => nabla_symm h p i k j]
  ring

end Ricci5.HeatGauge
