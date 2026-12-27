import Ricci5.KummerHeatGaugeScalar
import Ricci5.KummerBochnerImage

/-! # Connection coefficients reconstructed from derivatives of the cometric -/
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

def coord (i : Index5) : Space5 := Pi.single i 1

def A (g : Space5 → MetricMatrix) (x : Space5) : Square := fun i j => (g x)⁻¹ i j

theorem sym_A (h : RegularAt g x) : Symm (A g x) := real_metric_symm h.at_point.inv

theorem pair_coord (g : Space5 → MetricMatrix) (i j : Index5) :
    pair g (fun _ => coord i) (fun _ => coord j) = fun x => A g x i j := by
  funext x
  simp [pair,contract,coord,A,Pi.single_apply]

theorem first_A (h : RegularAt g x) (i j k : Index5) :
    ∂₀ (fun y => A g y i j) k x = (∑ l, A g x j l * H g (coord i) x k l) +
      (∑ l, A g x i l * H g (coord j) x k l) := by
  rw [←pair_coord,pair_grad (b:=fun _ => coord i) (c:=fun _ => coord j) h (fun _ => differentiableAt_const _) (fun _ => differentiableAt_const _)]
  simp [contract,H,coord,Pi.single_apply,A,fun l => real_metric_symm h.at_point.inv l j]

def gradA (g : Space5 → MetricMatrix) (x : Space5) (k i j : Index5) :=
  ∑ l, A g x k l * ∂₀ (fun y => A g y i j) l x

def C (g : Space5 → MetricMatrix) (x : Space5) (i : Index5) : Square :=
  fun j k => H g (coord i) x j k

theorem gradA_eq (h : RegularAt g x) (k i j : Index5) :
    gradA g x k i j = raise (A g x) (C g x i) k j + raise (A g x) (C g x j) k i := by
  simp only [gradA,first_A h,mul_add,Finset.sum_add_distrib,Finset.mul_sum,raise,form,C]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => by ring

theorem koszul_eq (h : RegularAt g x) (i : Index5) :
    koszul (gradA g x) i = raise (A g x) (C g x i) := by
  have e l : Symm (C g x l) := H_symm h (coord l)
  funext j k
  simp only [koszul,gradA_eq h,raise]
  rw [swap (e i) (A g x k) (A g x j),swap (e j) (A g x k) (A g x i),
    swap (e k) (A g x j) (A g x i)]
  ring

end Ricci5.HeatGauge
