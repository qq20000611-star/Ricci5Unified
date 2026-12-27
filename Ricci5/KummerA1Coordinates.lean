import Ricci5.KummerA1Lower

/-! # Spatial coordinate functions and the axis projection -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


variable {S T R : ℝ}

def unit (j : Dir) (i : Ix) : ℝ := if j = some i then 1 else 0
def clockUnit (j : Dir) : ℝ := if j = none then 1 else 0

theorem unit_eq (j : Dir) (i : Ix) : (dir j).2 i = unit j i := by
  cases j with
  | none => simp [dir,unit]
  | some l =>
    by_cases h : l=i
    · simp [dir,e,unit,h]
    simp [dir,e,unit,h,Ne.symm h]

theorem sp_line (z : Y) (i : Ix) (j : Dir) (s : ℝ) :
    sp i (line z (dir j) s) = sp i z + s * unit j i := by
  change (z.2+s • (dir j).2) i = _
  simp [unit_eq,sp]

theorem time_line_eq (z : Y) (i : Dir) (s : ℝ) :
    (line z (dir i) s).1 = z.1 + s * clockUnit i := by
  cases i <;> simp [dir,line,clockUnit]

@[simp] theorem pd_sp (j : Dir) (i : Ix) : pd j (sp i) = fun _ => unit j i := by
  funext z
  apply pd_eq (sp_smooth i) (i:=j)
  simp only [sp_line]
  simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const (unit j i)).const_add (sp i z)

theorem sp_bdd (S T R : ℝ) (i : Ix) : B (cyl S T R) (sp i) :=
  B.of_bound (C:=R) fun _ h => (sp_lt h i).le

theorem sp_reg (S T R : ℝ) (p : Fraction a) (n : ℕ) (i : Ix) :
    Reg (cyl S T R) a n (sp i) := by
  have f : Smooth (cyl S T R) (sp i) := fun _ _ => (sp_smooth i).contDiffAt
  have b := sp_bdd S T R i
  have q := tick_of_dt p (cyl_convex _ _ _) f b (by rw [Dt,pd_sp]; exact B.const _ _)
  have h := osc_of_grad p f b q (fun j => by rw [X,pd_sp]; exact B.const _ _)
  apply reg_of_order f ⟨b,h⟩ (fun _ => q)
  intro j l _
  rw [pd_sp]; exact Reg.const _ _ _ _

theorem sp_axis (z : Y) : sp 0 (axis z) = sp 0 z := by simp [axis,sp,axisPt,e]

theorem axis_line (z : Y) (i : Dir) (s : ℝ) :
    axis (line z (dir i) s) = if i = some 0 ∨ i = none then
      line (axis z) (dir i) s else axis z := by
  cases i with
  | none => simp [time_line,axis]
  | some i =>
    by_cases j : i=0
    · subst i; simp [space_line,axis,axisPt,e,add_smul]
    simp [space_line,axis,axisPt,e,j,Ne.symm j]

end Ricci5.Kummer.AxisChart
