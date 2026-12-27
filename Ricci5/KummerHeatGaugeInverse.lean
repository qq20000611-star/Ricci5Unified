import Ricci5.KummerHeatGaugeTest
import Ricci5.FibreDualSmooth

/-! # Differentiating the inverse in a fixed covector test -/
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

variable {L B : MetricMatrix}

theorem test_inverse (h : RegularAt g x) (hp : p = g x *ᵥ v)
    (u : B * g x + (g x)⁻¹ * L = 0) :
    contract B p p = -contract L v v := by
  have e : (g x)⁻¹ *ᵥ p = v := by
    rw [hp,mulVec_mulVec,nonsing_inv_mul _ h.at_point.det_pos.ne'.isUnit,one_mulVec]
  have f : p ᵥ* (g x)⁻¹ = v := by
    rw [←mulVec_transpose,show ((g x)⁻¹)ᵀ = (g x)⁻¹ from mat_sym (sym_A h),e]
  have d : B *ᵥ p = -((g x)⁻¹ *ᵥ (L *ᵥ v)) := by
    rw [hp,mulVec_mulVec,mulVec_mulVec,eq_neg_of_add_eq_zero_left u,neg_mulVec]
  rw [contract_dot,d,dotProduct_neg,dotProduct_mulVec,f,contract_dot]

theorem diff_A (h : RegularAt g x) : EntryDiff (fun y => (g y)⁻¹) x :=
  fun i j => (inv_c2 h i j).differentiableAt (by norm_num)

theorem partial_dualSq (h : RegularAt g x) (p : Space5) (i : Index5) :
    ∂₀ (dualSq g p) i x = quad p (fun j k => ∂₀ (fun y => A g y j k) i x) := by
  rw [←quad_partial (m:=A g) (diff_A h)]
  congr 1
  funext y
  exact (quad_contract p (A g y)).symm

theorem dual_d (h : RegularAt g x) (hp : p = g x *ᵥ v) (i : Index5) :
    ∂₀ (dualSq g p) i x = -quad v (fun j k => ∂₀ (fun y => g y j k) i x) := by
  have u := matD_congr (A:=fun y => (g y)⁻¹ * g y) (B:=fun _ => 1)
    (h.positive.mono fun _ t => nonsing_inv_mul _ t.det_pos.ne'.isUnit) i
  rw [matD_mul (diff_A h) (fun j k => (h.smooth j k).differentiableAt (by norm_num)),
    show matD (fun _ => 1) i x = 0 from by ext; simp [matD]] at u
  rw [partial_dualSq h,quad_contract,quad_contract]
  exact test_inverse h hp u

theorem dual_dd (h : RegularAt g x) (p : Space5) (i k : Index5) :
    ∂₀ (∂₀ (dualSq g p) k) i x =
      quad p (fun j l => ∂₀ (∂₀ (fun y => A g y j l) k) i x) := by
  rw [partial_germ_eq (h.near.mono fun _ t => partial_dualSq t p k)]
  exact quad_partial (m:=fun y j l => ∂₀ (fun u => A g u j l) k y)
    (fun j l => SpatialJet.partial_differentiable (inv_c2 h j l) k) p i

theorem lap_dualSq (h : RegularAt g x) (p : Space5) :
    lap g (dualSq g p) x = quad p (fun i j => lap g (fun y => A g y i j) x) := by
  rw [lap]
  simp only [dual_dd h]
  exact (quad_weight (b:=A g x)
    (r:=fun k l i j => ∂₀ (∂₀ (fun y => A g y i j) l) k x) p).symm

end Ricci5.HeatGauge
