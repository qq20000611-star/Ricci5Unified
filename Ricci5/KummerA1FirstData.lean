import Ricci5.KummerA1MovingFrame

/-! # Unanchored unit-speed coordinates and parallel orthonormal normal frames -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

open scoped Matrix
variable {F H Z : Scalar} {G : MF Ix} {A M P Q : MF N} {D : Set Y} {a d r c ε S T L : ℝ}
  {i j l : N} {b : Ix} {z y : Y} {W : VF Ix} {φ : Position}

/-- No choice of arclength origin or of initial frame is imposed. -/
structure FirstData (D : Set Y) (G : MF Ix) (Z : Scalar) (A : MF N) : Prop where
  axis : Smooth D Z
  speed : EqOn (X 0 Z) (atZ Z (density G))⁻¹ D
  frame : SM D A
  metric : Ortho D (normalMetric G Z) A
  transport : Parallel D (generator G Z) A

theorem from_axes (h : Axes S T r L a G Z A) : FirstData (cyl S T L) G Z A :=
  ⟨h.arc.smooth,h.arc.dx,h.regular.smooth,h.orth,h.parallel⟩

theorem FirstData.unit (h : FirstData D (shear F) Z A) (e : z ∈ D) : X 0 Z z = 1 := by
  simpa [shear_density,atZ] using h.speed e

theorem FirstData.origin_velocity (h : FirstData D (shear F) Z A) :
    EqOn (w₀ Z) (Dt Z) D := fun z e => by rw [w₀,Pi.div_apply,h.unit e,div_one]

theorem FirstData.steady [OpenD D] (h : FirstData D (shear F) Z A)
    (e : z ∈ D) : X 0 (Dt Z) z = 0 := by
  have k : EqOn (X 0 Z) (fun _ => 1) D := fun _ m => h.unit m
  exact (h.axis.swap _ _ e).trans ((pd_congr k none e).trans (by rw [pd_constant]))

theorem FirstData.orthogonal (h : FirstData D (shear F) Z A) (e : z ∈ D) :
    (mat A z)ᵀ * mat A z = 1 := by
  simpa only [shear_normal,Matrix.mul_one] using h.metric z e

theorem FirstData.inv (h : FirstData D (shear F) Z A) (e : z ∈ D) :
    (mat A z)⁻¹ = (mat A z)ᵀ := Matrix.inv_eq_left_inv (h.orthogonal e)

theorem FirstData.skew (h : FirstData D (skewMetric a ε) Z A) (l : D ⊆ past) :
    Parallel D (angular a ε) A := by
  intro z e
  rw [h.transport e,mat_mm,skew_generator (l e) (h.unit e),mat_mm]

end Sharp

end Ricci5.Kummer.AxisChart
