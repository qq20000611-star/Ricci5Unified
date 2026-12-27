import Ricci5.KummerA1Axis
import Ricci5.KummerA1Leibniz

/-! # Local inversion and the signs of coordinate derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {D D' : Set Y} {k : ℕ} {a S T R : ℝ}
  {z y : Y} {i j l m : Ix} {F : Scalar}


def flipPos : Position := fun z => reflect z.2
def mirror := inversion.apply
def HasParity (D : Set Y) (s : ℝ) (F : Scalar) := ∀ z ∈ D, F (mirror z) = s * F z

theorem mirror_eq (z : Y) : mirror z = (z.1,reflect z.2) := invert_apply z
theorem mirror_lift : mirror = lift flipPos := funext mirror_eq

@[simp] theorem mirror_axis (z : Y) : mirror (axis z) = axis z := by simp [mirror_eq,axis]
@[simp] theorem axis_mirror (z : Y) : axis (mirror z) = axis z := by
  simp [axis,mirror_eq,reflectSign]
@[simp] theorem mirror_twice (z : Y) : mirror (mirror z) = z := by simp [mirror_eq]

theorem mirror_in (e : z ∈ cyl S T R) : mirror z ∈ cyl S T R := by
  simpa [cyl_mem,mirror_eq] using e

theorem mirror_subst (S T R : ℝ) (p : Fraction a) (k : ℕ) :
    Subst (cyl S T R) (cyl S T R) a k flipPos := by
  constructor
  · rw [←mirror_lift]; exact fun _ j => mirror_in j
  intro i
  exact (sp_reg S T R p k i).smul (reflectSign i)

theorem Reg.mirror3 (f : Reg (cyl S T R) a 3 F) (p : Fraction a) :
    Reg (cyl S T R) a 3 (F ∘ mirror) := by
  rw [mirror_lift]; exact f.compThree p (mirror_subst _ _ _ p 3)

theorem Reg.mirror2 (f : Reg (cyl S T R) a 2 F) (p : Fraction a) :
    Reg (cyl S T R) a 2 (F ∘ mirror) := by
  rw [mirror_lift]; exact f.compTwo p (mirror_subst _ _ _ p 2)

theorem Smooth.mirror_map (f : Smooth (cyl S T R) F) :
    Smooth (cyl S T R) (F ∘ mirror) := by
  rw [mirror_lift]
  apply f.compose
  · exact fun _ _ => (reflection.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      contDiff_snd).contDiffAt
  rw [←mirror_lift]; exact fun _ j => mirror_in j

theorem Smooth.mirror_pd (f : Smooth (cyl S T R) F) (d : Dir) (e : z ∈ cyl S T R) :
    pd d (F ∘ mirror) z = inversion.sign d * pd d F (mirror z) := by
  apply f.mirror_map.read _ e
  have h := (f.along d (mirror_in e)).comp_of_eq (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_mul (inversion.sign d)) (by simp)
  simp only [Function.comp_def,mirror,Motion.line_map]
  simpa [Function.comp_def,mirror,mul_comm] using h

end Ricci5.Kummer.AxisChart
