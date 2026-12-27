import Ricci5.KummerB2Contraction
import Ricci5.KummerBianchiChange

/-! # Naturality of the scalar Laplacian on the variation trace -/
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
open Bochner (inv_c2 covHess scalarLap)

theorem trace_smooth (r : RegularAt g x) (a : MatC 2 T x) :
    ContDiffAt ℝ 2 (fibreTrace g T) x := by
  unfold fibreTrace
  simp only [trace,diag_apply,Matrix.mul_apply]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (inv_c2 r i j).mul (a j i)

def dScalar (f : X → ℝ) (x : X) : X := fun i => D f i x

variable [FlatShape] {a b : X → ℝ}

theorem dScalar_pull (c : MetricChangeAt g h F x) (d : ContDiffAt ℝ 2 b (F x))
    (e : a =ᶠ[𝓝 x] b ∘ F) :
    dScalar a =ᶠ[𝓝 x] pullForm F (dScalar b) := by
  have u : ∀ᶠ y in 𝓝 (F x), DifferentiableAt ℝ b y :=
    (d.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
  filter_upwards [c.near,c.smooth.continuousAt.eventually u,e.eventuallyEq_nhds] with y k s t
  funext i
  rw [dScalar,partial_germ_eq t]
  exact partial_comp s (k.smooth.differentiableAt (by norm_num)) i

theorem scalar_pull (c : MetricChangeAt g h F x) (d : ContDiffAt ℝ 2 b (F x))
    (e : a =ᶠ[𝓝 x] b ∘ F) : scalarLap g a x = scalarLap h b (F x) := by
  have u := dScalar_pull c d e
  have v : gradOne g (dScalar a) x = gradOne g (pullForm F (dScalar b)) x := by
    ext i j
    have w : (fun y => dScalar a y j) =ᶠ[𝓝 x] fun y => pullForm F (dScalar b) y j :=
      u.mono fun _ p => congrFun p j
    rw [gradOne,gradOne,partial_germ_eq w,connOne,connOne,u.self_of_nhds]
  rw [first c (v:=dScalar b) (jet_diff d)] at v
  change (∑ i, ∑ k, (g x)⁻¹ i k * gradOne g (dScalar a) x i k) =
    ∑ i, ∑ k, (h (F x))⁻¹ i k * gradOne h (dScalar b) (F x) i k
  simp only [v,Frame.matrix_at]
  refine (Frame.contract_two (jac F x) (g x)⁻¹ (gradOne h (dScalar b) (F x))).trans ?_
  rw [c.metric.self_of_nhds,Frame.inverse c.jac_unit]

theorem trace_lap_pull (c : MetricChangeAt g h F x) (d : MatC 2 T (F x)) :
    scalarLap g (fibreTrace g (pb F T)) x =
      scalarLap h (fibreTrace h T) (F x) :=
  scalar_pull c (trace_smooth c.target d) (fibreTrace_change c EventuallyEq.rfl)

end Local
end Ricci5.Kummer.AxialGauge
