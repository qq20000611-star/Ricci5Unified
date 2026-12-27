import Ricci5.KummerHeatGaugeSquare
import Ricci5.ChartCalculus

/-! # Constant-vector tests for bilinear forms and spatial derivatives -/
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

open Kummer.AxisHeat Parametrix HeatJet Ricci5.Bochner
local notation "N" => Ricci5.Bochner.inner
variable {a : Square}

def quad (v : Space5) (a : Square) := ∑ i, ∑ j, (v i * v j) * a i j

theorem quad_contract (v : Space5) (a : Square) : quad v a = contract (of a) v v := by
  simp only [quad,contract,of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem quad_add (v : Space5) (a b : Square) : quad v (a + b) = quad v a + quad v b := by
  simp only [quad,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem polar (v w : Space5) (a : Square) (s : Symm a) :
    quad (v+w) a = quad v a + quad w a + 2 * contract (of a) v w := by
  have e : contract (of a) w v = contract (of a) v w := by
    simp only [contract,of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [s i j,mul_comm (w j)]
  rw [two_mul,←e]
  conv => rhs; arg 2; lhs; rw [e]
  simp only [quad_contract,contract,of_apply,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  ring

theorem separate (s : Symm a) (e : ∀ v, quad v a = 0) : a = 0 := by
  funext i j
  have u := polar (coord i) (coord j) a s
  simp [e,contract,coord,Pi.single_apply] at u
  exact u

theorem quad_partial {m : Space5 → Square} (d : ∀ i j, DifferentiableAt ℝ (fun y => m y i j) x)
    (v : Space5) (l : Index5) :
    ∂₀ (fun y => quad v (m y)) l x = quad v (fun i j => ∂₀ (fun y => m y i j) l x) := by
  let f i j (y : Space5) := v i * v j * m y i j
  have h i j : DifferentiableAt ℝ (f i j) x := (d i j).const_mul _
  rw [show (fun y => quad v (m y)) = (fun y => ∑ i, ∑ j, f i j y) from rfl,
    partial_sum_at (f:=fun i y => ∑ j, f i j y)
      (fun i => DifferentiableAt.fun_sum fun j _ => h i j)]
  exact Finset.sum_congr rfl fun i _ => (partial_sum_at (f:=f i) (h i) l).trans
    (Finset.sum_congr rfl fun j _ => partial_scale _ _ _ _)

theorem quad_weight {b : Square} {r : Ix → Ix → Square} (v : Space5) :
    quad v (fun i j => ∑ k, ∑ l, b k l * r k l i j) =
      ∑ k, ∑ l, b k l * quad v (r k l) := by
  simp only [quad,Finset.mul_sum]
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

end Ricci5.HeatGauge
