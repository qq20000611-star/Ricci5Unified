import Ricci5.ShiftedSlicePath

/-! Expansion of the commutator of the two lifts. The mixed component
now has only first derivatives of the parameter path. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
variable {d m : ℕ}
variable {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}
  {q : CoordinateSpace d}

variable {V : GaugeFamily d m}

theorem path_fibre (r : ∀ A k, DifferentiableAt ℝ (fun y => V A (P u) y k) q)
    (a : Fin 2) (i k : Fin d) :
    D (fun y => pathLift V P u a y k) i q =
      ∑ A, D (fun y => V A (P u) y k) i q * speed P u a A := by
  have f (A) : DifferentiableAt ℝ (fun _ : CoordinateSpace d => speed P u a A) q :=
    differentiableAt_const _
  unfold pathLift
  rw [partial_sum_at (f:=fun A y => V A (P u) y k * speed P u a A)
    (fun A => (r A k).mul (f A))]
  apply Finset.sum_congr rfl
  intro A _
  rw [partial_mul_at (r A k) (f A),partialDeriv_const,mul_zero,add_zero]

theorem lift_product (r : ∀ A k, DifferentiableAt ℝ (fun y => V A (P u) y k) q)
    (a b : Fin 2) (i k : Fin d) :
    pathLift V P u a q i * D (fun y => pathLift V P u b y k) i q =
      ∑ A, ∑ B, V A (P u) q i * D (fun y => V B (P u) y k) i q *
        speed P u a A * speed P u b B := by
  rw [path_fibre r,pathLift,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

theorem path_bracket (r : ∀ A k, DifferentiableAt ℝ (fun y => V A (P u) y k) q)
    (k : Fin d) :
    verticalBracket (pathLift V P u 0) (pathLift V P u 1) q k =
      ∑ A, ∑ B, verticalBracket (V A (P u)) (V B (P u)) q k *
        speed P u 0 A * speed P u 1 B := by
  have e (i) :
      pathLift V P u 0 q i * D (fun y => pathLift V P u 1 y k) i q -
      pathLift V P u 1 q i * D (fun y => pathLift V P u 0 y k) i q =
        ∑ A, ∑ B, (V A (P u) q i * D (fun y => V B (P u) y k) i q -
          V B (P u) q i * D (fun y => V A (P u) y k) i q) *
          speed P u 0 A * speed P u 1 B := by
    rw [lift_product r,lift_product r]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro A _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun B _ => by ring
  simp only [verticalBracket,e,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_comm

def mixedFirst (V : GaugeFamily d m) (P : CoordinateSpace 2 → CoordinateSpace m)
    (u : CoordinateSpace 2) (q : CoordinateSpace d) (k : Fin d) :=
  ∑ A, ∑ B, (D (fun p => V A p q k) B (P u) *
    (speed P u 1 B * speed P u 0 A - speed P u 0 B * speed P u 1 A) +
     verticalBracket (V A (P u)) (V B (P u)) q k * speed P u 0 A * speed P u 1 B)

theorem first_order (h : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u)
    (s : ∀ A k, DifferentiableAt ℝ (fun p => V A p q k) (P u))
    (r : ∀ A k, DifferentiableAt ℝ (fun y => V A (P u) y k) q) (k : Fin d) :
    D (fun y => pathLift V P y 0 q k) 1 u - D (fun y => pathLift V P y 1 q k) 0 u +
      verticalBracket (pathLift V P u 0) (pathLift V P u 1) q k = mixedFirst V P u q k := by
  rw [mixed_cancel h k (fun A => s A k),path_bracket r]
  simp only [mixedFirst,Finset.sum_add_distrib]

end Ricci5.LocalMetric.ShiftedSlice
