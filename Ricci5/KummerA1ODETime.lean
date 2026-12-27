import Ricci5.KummerA1ODEVariation
import Ricci5.KummerA1ArcRegular

/-! # No fourth derivative in the time regularity of the frame -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {A B V W : N → Scalar} {M L : N → N → Scalar} {F G : Scalar}
  {z y : Y} {S T R r a C : ℝ}


structure LinearData (S T R a : ℝ) (M : N → N → Scalar) (V : N → Scalar)
    : Prop extends SmallODE S T R M where
  matrix : ∀ i j, Reg (cyl S T R) a 2 (M i j)
  axisMatrix : ∀ i j, Axial (cyl S T R) (M i j)
  source : ∀ i, Reg (cyl S T R) a 2 (V i)
  axisSource : ∀ i, Axial (cyl S T R) (V i)
  constant : ∀ i, EqOn (X 0 (V i)) (fun _ => 0) (cyl S T R)

theorem LinearData.v (h : LinearData S T R a M V) (i : N) :
    Smooth (cyl S T R) (V i) := (h.source i).smooth

theorem LinearData.end_smooth (h : LinearData S T R a M V) (i : N) :
    Smooth (cyl S T R) (endpoint M V i) := h.toSmallODE.smooth_end h.v i

theorem LinearData.ode (h : LinearData S T R a M V) :
    IntegralODE (cyl S T R) M V (endpoint M V) := h.toSmallODE.integral h.v h.axisSource

theorem LinearData.axial (h : LinearData S T R a M V) (i : N) :
    Axial (cyl S T R) (endpoint M V i) := h.ode.axial h.axisSource i

theorem LinearData.c0 (h : LinearData S T R a M V) (p : Fraction a) (i : N) :
    Reg (cyl S T R) a 0 (endpoint M V i) := h.toSmallODE.reg_end p h.matrix h.source i

theorem LinearData.reg_t (h : LinearData S T R a M V) (p : Fraction a) (i : N) :
    Reg (cyl S T R) a 0 (Dt (endpoint M V i)) := by
  have d := h.ode.differentiate h.smooth h.end_smooth h.v
  have f : ∀ i, Reg (cyl S T R) a 0 (variation M V (endpoint M V) i) := fun i =>
    (h.source i).dt.add ((reg_act (M:=matD M) (fun i j => (h.matrix i j).dt)
      (h.c0 p) i).primitive0 p)
  have g : ∀ i, Axial (cyl S T R) (variation M V (endpoint M V) i) := by
    intro j z e
    exact congrArg₂ (· + ·) ((h.axisSource j).tangent (h.v j) (i:=none) (Or.inr rfl) e)
      (prim_axial _ _ e)
  exact d.reg0 h.toSmallODE p h.matrix f g (fun j => (h.end_smooth j).partial none) i

end Ricci5.Kummer.AxisChart
