import Ricci5.KummerB2Flux
import Ricci5.KummerBianchiChange
import Ricci5.KummerScaledChange

/-! # Invariance of divergence and of the Lie derivative -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Local
open Schauder.SecondOrder.Change
open OrthogonalSlice (fibreRicci lieMetric)
local notation "Γ" => christoffel
variable {g h T : X → Mx} {x q : X} {F : X → X}

open Schauder.SecondOrder
variable [FlatShape] {V W : X → X}

theorem gradient (c : MetricChangeAt g h F x) (s : ContDiffAt ℝ 2 W (F x))
    (b : lowerField g V =ᶠ[𝓝 x] pullForm F (lowerField h W)) :
    gradOne g (lowerField g V) x =
      (jac F x)ᵀ * gradOne h (lowerField h W) (F x) * jac F x := by
  rw [grad_congr b,first c (v:=lowerField h W) (fun j =>
    (lower_c2 c.target (contDiffAt_pi.mp s) j).differentiableAt (by norm_num))]

theorem lie_change (c : MetricChangeAt g h F x)
    (a : ContDiffAt ℝ 2 V x) (s : ContDiffAt ℝ 2 W (F x))
    (b : lowerField g V =ᶠ[𝓝 x] pullForm F (lowerField h W)) :
    (show Mx from lieMetric g V x) =
      (jac F x)ᵀ * (show Mx from lieMetric h W (F x)) * jac F x := by
  have sy (G : X → Mx) (u : X → X) (z : X) :
      symGrad G u z = gradOne G u z + (gradOne G u z)ᵀ := by ext i j; rfl
  rw [lie_eq c.source (W:=V) (fun j => (contDiffAt_pi.mp a j).differentiableAt (by norm_num)),
    lie_eq c.target (W:=W) (fun j => (contDiffAt_pi.mp s j).differentiableAt (by norm_num)),
    sy,sy,gradient c s b]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_assoc]

theorem div_change (c : MetricChangeAt g h F x)
    (a : ContDiffAt ℝ 2 V x) (s : ContDiffAt ℝ 2 W (F x))
    (b : lowerField g V =ᶠ[𝓝 x] pullForm F (lowerField h W)) :
    vectorDiv g V x = vectorDiv h W (F x) := by
  rw [← trace_grad_one c.source (W:=V)
      (fun j => (contDiffAt_pi.mp a j).differentiableAt (by norm_num)),
    ← trace_grad_one c.target (W:=W)
      (fun j => (contDiffAt_pi.mp s j).differentiableAt (by norm_num))]
  simp only [gradient c s b,Frame.matrix_at]
  refine (Frame.contract_two (jac F x) (g x)⁻¹ (gradOne h (lowerField h W) (F x))).trans ?_
  rw [c.metric.self_of_nhds,Frame.inverse c.jac_unit]

end Local
end Ricci5.Kummer.AxialGauge
