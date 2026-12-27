import Ricci5.KummerA1NormalCompatibility

/-! # Conservation of the metric pairing along a parallel frame -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y}


theorem Axial.pinned (v : Axial (cyl S T R) F) (f : Smooth (cyl S T R) F)
    (h : EqOn (X 0 F) (fun _ => 0) (cyl S T R)) (e : z ∈ cyl S T R) :
    F z = F (center z) := by
  have d : ∀ i, EqOn (X i F) (fun _ => 0) (cyl S T R) := by
    intro i
    by_cases n : i=0
    · subst i; exact h
    exact v.normal f n
  have b := f.space (cyl_convex _ _ _) (center_in e) e rfl (C:=0)
    (fun _ j i => by rw [d i (path_in (cyl_convex _ _ _) (center_in e) e j),abs_zero])
  simpa [sub_eq_zero] using b

def Parallel (D : Set Y) (M A : MF N) := EqOn (mat (MX 0 A)) (mat (mm M A)) D

theorem Compatible.deriv (c : Compatible D P M) (v : Parallel D M A)
    (u : SM D P) (h : SM D A) (e : z ∈ D) :
    mat (MX 0 (mm (mm (trp A) P) A)) z = 0 := by
  have b : mat (MD (some 0) A) z = mat M z * mat A z := v e
  rw [MX,(h.tr.mm_reg u).deriv h _ e,h.tr.deriv u _ e,mat_Dtr,mat_mm,mat_tr,b,
    Matrix.transpose_mul]
  let T := mat A z
  have w := congrArg (fun B => Tᵀ * B * T) (c z e)
  simp only [Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc] at w
  simpa only [MX,Matrix.add_mul,Matrix.mul_assoc,T] using w

theorem Compatible.pinned (c : Compatible (cyl S T R) P M) (v : Parallel (cyl S T R) M A)
    (u : SM (cyl S T R) P) (h : SM (cyl S T R) A)
    (p : AxisM (cyl S T R) P) (f : AxisM (cyl S T R) A) (e : z ∈ cyl S T R) :
    (mat A z)ᵀ * mat P z * mat A z =
    (mat A (center z))ᵀ * mat P (center z) * mat A (center z) := by
  apply Matrix.ext
  intro i j
  apply (((f.tr.mul p).mul f) i j).pinned (((h.tr.mm_reg u).mm_reg h) i j) _ e
  exact fun _ l => congrArg (fun B => B i j) (c.deriv v u h l)

end Ricci5.Kummer.AxisChart
