import Ricci5.KummerA1Mirror
import Ricci5.KummerA1Compatibility

/-! # Parity differentiation, signed averaging, and axis traces -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {G H P Q A : MF Ix} {D D' : Set Y} {k : ℕ} {a S T R : ℝ}
  {z y : Y} {i j l m : Ix} {F U : Scalar} {b c : ℝ}


theorem HasParity.deriv (h : HasParity (cyl S T R) b F)
    (f : Smooth (cyl S T R) F) (d : Dir) :
    HasParity (cyl S T R) (inversion.sign d*b) (pd d F) := by
  intro z e
  have l : EqOn (F ∘ mirror) (fun u => b * F u) (cyl S T R) := h
  have r := pd_congr l d e
  rw [f.mirror_pd d e,f.pscale _ _ e] at r
  rw [mul_assoc,←r,←mul_assoc,Motion.sign_sq,one_mul]

theorem HasParity.dx (h : HasParity (cyl S T R) b F)
    (f : Smooth (cyl S T R) F) (i : Ix) :
    HasParity (cyl S T R) (reflectSign i*b) (X i F) := h.deriv f (some i)

theorem HasParity.zero (h : HasParity (cyl S T R) (-1) F) (e : z ∈ cyl S T R) :
    F (axis z) = 0 := by
  have r := h _ (axis_in e)
  rw [mirror_axis] at r
  linarith

theorem Axial.even (h : Axial (cyl S T R) F) : HasParity (cyl S T R) 1 F := by
  intro z e
  rw [h (mirror_in e),h e,one_mul,Function.comp_apply,Function.comp_apply,axis_mirror]

def symPart (b : ℝ) (F : Scalar) : Scalar := fun z => (1/2)*(F z+b*F (mirror z))
theorem signed_part (D : Set Y) (b : ℝ) (h : b*b=1) (F : Scalar) :
    HasParity D b (symPart b F) := by
  intro z _
  rw [symPart,symPart,mirror_twice]
  linear_combination -F (mirror z) / 2 * h

theorem Reg.symPart3 (f : Reg (cyl S T R) a 3 F) (p : Fraction a) (b : ℝ) :
    Reg (cyl S T R) a 3 (symPart b F) :=
  (f.add ((f.mirror3 p).smul b)).smul (1/2)

theorem Smooth.symPart_pd (f : Smooth (cyl S T R) F) (d : Dir)
    (e : z ∈ cyl S T R) (b : ℝ) :
    pd d (symPart b F) z = symPart (b*inversion.sign d) (pd d F) z := by
  have s := (Smooth.const (cyl S T R) b).mul f.mirror_map
  have r : symPart b F = fun y => (1/2)*((F + (fun _ : Y => b) * (F ∘ mirror)) y) := rfl
  rw [r,(f.add s).pscale _ _ e,f.padd s d e,Pi.add_apply,
    (Smooth.const _ b).pmul f.mirror_map _ e,pd_constant]
  simp [symPart,f.mirror_pd d e,mul_assoc]

end Ricci5.Kummer.AxisChart
