import Ricci5.KummerB2Density
import Ricci5.KummerB2Normal
import Ricci5.FibreVolumeTrace

/-! # The coordinate divergence formula with the true volume density -/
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

def density (g : X → Mx) (x : X) := Real.sqrt (g x).det

theorem density_smooth (h : RegularAt g x) : ContDiffAt ℝ 2 (density g) x :=
  (MatC.det (A:=g) h.smooth).sqrt h.at_point.det_pos.ne'

theorem contracted (r : RegularAt g x) (k) :
    trace ((g x)⁻¹ * matD g k x) = 2 * ∑ i, Γ g x i i k := by
  let W : X → X := fun _ => Pi.single k 1
  have a : (show Mx from lieMetric g W x) = matD g k x := by
    ext i j
    simp [W,lieMetric,matD,Pi.single_apply]
  rw [← a,trace_lie r (W:=W) (fun _ => differentiableAt_const _)]
  simp [vectorDiv,W,Pi.single_apply]

theorem density_d (r : RegularAt g x) (k) :
    D (density g) k x = (∑ i, Γ g x i i k) * density g x := by
  let H := fun t : ℝ => g (x+t • Pi.single k 1)
  have h₀ : H 0 = g x := by simp [H]
  have d := DifferentialGeometry.Integral.Measure.hasDerivAt_sqrt_det_eq_half_trace_inv_mul
    H (matD g k x) 0 (fun i j => Marking.partial_line
      ((r.smooth i j).differentiableAt (by norm_num)) k)
    (by rw [h₀]; exact r.at_point.det_pos)
  rw [h₀,contracted r] at d
  refine ((Marking.partial_line ((density_smooth r).differentiableAt (by norm_num)) k).unique d).trans ?_
  unfold density
  ring

theorem divergence_density {W : X → X} (r : RegularAt g x)
    (s : ContDiffAt ℝ 1 W x) : vectorDiv g W x * density g x =
    ∑ k, D (fun y => density g y * W y k) k x := by
  have d := (density_smooth r).differentiableAt (by norm_num)
  have e k := (contDiffAt_pi.mp s k).differentiableAt (by norm_num)
  simp only [partial_mul_at d (e _),density_d r,vectorDiv,Finset.sum_add_distrib,
    Finset.sum_mul,add_mul,mul_assoc]
  rw [Finset.sum_comm (f:=fun i k => Γ g x i i k * _),add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Local
end Ricci5.Kummer.AxialGauge
