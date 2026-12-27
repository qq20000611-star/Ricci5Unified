import Ricci5.KummerHeatGaugeLie

/-! # Equivalence of the tested inverse parabolic and Ricci residuals -/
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

open OrthogonalSlice
variable {L B : MetricMatrix}

def system (g : Space5 → MetricMatrix) (x : Space5) : Square :=
  (fun i j => lap g (fun y => A g y i j) x) + forcing (A g x) (gradA g x)

def metricRate (g : Space5 → MetricMatrix) (x : Space5) (i j : Index5) :=
  lieMetric g (W g) x i j - 2 * ricci g x i j

theorem rate_quad (h : RegularAt g x) (v : Space5) :
    quad v (metricRate g x) = -quad (g x *ᵥ v) (system g x) := by
  let p := g x *ᵥ v
  have hv : (g x)⁻¹ *ᵥ p = v := by
    rw [show p = g x *ᵥ v from rfl,mulVec_mulVec,
      nonsing_inv_mul _ h.at_point.det_pos.ne'.isUnit,one_mulVec]
  have d : quad v (metricRate g x) = quad v (lieMetric g (W g) x) -
      2 * contract (ricci g x) v v := by
    simp only [quad,metricRate,mul_sub,Finset.sum_sub_distrib,contract,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [d,lie_quad h,system,quad_add,←lap_dualSq h,quad_contract _ (forcing _ _),reaction h]
  linarith only [scalar h _ hv]

theorem rate_test (h : RegularAt g x) (u : B * g x + (g x)⁻¹ * L = 0) (v : Space5) :
    quad v (fun i j => L i j - metricRate g x i j) =
    -quad (g x *ᵥ v) (fun i j => B i j - system g x i j) := by
  have e (a b : Square) (v : Space5) : quad v (fun i j => a i j - b i j) =
      quad v a - quad v b := by simp only [quad,mul_sub,Finset.sum_sub_distrib]
  rw [e (fun i j => L i j) (metricRate g x),e (fun i j => B i j) (system g x),rate_quad h,quad_contract _ (fun i j => L i j),quad_contract _ (fun i j => B i j)]
  have t := test_inverse h (v:=v) rfl u
  change contract L v v - _ = -(contract B _ _ - _)
  rw [t]
  ring

theorem rate_of_system (h : RegularAt g x) (u : B * g x + (g x)⁻¹ * L = 0)
    (s : Symm (fun i j => L i j - metricRate g x i j))
    (f : ∀ i j, B i j = system g x i j) (i j : Index5) :
    L i j = metricRate g x i j := by
  apply sub_eq_zero.mp
  have a := separate s fun v => by rw [rate_test h u]; simp [quad,f]
  exact congrArg (fun U : Square => U i j) a

end Ricci5.HeatGauge
