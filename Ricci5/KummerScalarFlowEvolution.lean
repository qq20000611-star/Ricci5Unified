import Ricci5.KummerScalarFlowCurvature

/-! # Scalar evolution for an ordinary, unnormalized Ricci flow -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.ScalarFlow

open LocalMetric LocalMetric.ShiftedSlice
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
local notation "R₀" => curvatureMatrix
local notation "C₀" => connectionMatrix
variable {g f h : MetricField} {x : Space5} {i j k l a b : Index5}

open Motion
open LocalMetric.ShiftedSlice.Bochner
variable {u v : Family} {z y : Z} {t : ℝ}

variable (s : ∀ᶠ y in 𝓝 z, Solution u y)
include s

def energy (g : MetricField) (x : Space5) :=
  gradSquare (g x)⁻¹ (ricciMatrix g x)

omit s in
theorem nonneg (r : (g x).PosDef) : 0 ≤ energy g x :=
  gradSquare_nonneg r.inv.posSemidef _

omit s in
theorem reaction (A B : MetricMatrix) :
    trace (((2:ℝ) • (A*B*A)) * Bᵀ) = 2 * gradSquare A B := by
  have h : Bᴴ = Bᵀ := Matrix.ext fun i j => by simp
  rw [gradSquare_trace,h,Matrix.smul_mul,trace_smul,smul_eq_mul]
  simp only [Matrix.mul_assoc]

theorem evolution : HasDerivAt (fun t => scalar (u t) z.2)
    (scalarLap (u z.1) (scalar (u z.1)) z.2 + 2 * energy (u z.1) z.2) z.1 := by
  have h := (inv_rate s).mul (ric_rate s).trans
  have d {A : ℝ → MetricMatrix} {B : MetricMatrix} (v : Vel A B z.1) :
      HasDerivAt (fun t => trace (A t)) (trace B) z.1 :=
    HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => v i i
  have e := d h
  rw [trace_add,reaction,(vary s).lap,add_comm] at e
  exact e

end Ricci5.ScalarFlow
