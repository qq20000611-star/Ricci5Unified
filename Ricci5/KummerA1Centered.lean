import Ricci5.KummerA1NormalBlock

/-! # Constant initial data and algebra on fields pulled back from the axis -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y}


theorem Axial.add {U : Scalar} (f : Axial D F) (g : Axial D U) : Axial D (F+U) :=
  fun _ e => congrArg₂ (· + ·) (f e) (g e)
theorem Axial.mul {U : Scalar} (f : Axial D F) (g : Axial D U) : Axial D (F*U) :=
  fun _ e => congrArg₂ (· * ·) (f e) (g e)
theorem Axial.neg (f : Axial D F) : Axial D (-F) :=
  fun _ e => congrArg Neg.neg (f e)
theorem axial_sum {ι : Type} [Fintype ι] {f : ι → Scalar} (v : ∀ i, Axial D (f i)) :
    Axial D (fun z => ∑ i, f i z) :=
  fun _ e => Finset.sum_congr rfl fun i _ => v i e

def AxisM {ι : Type} (D : Set Y) (A : MF ι) := ∀ i j, Axial D (A i j)

theorem AxisM.mul {ι : Type} [Fintype ι] {P Q : MF ι}
    (f : AxisM D P) (g : AxisM D Q) : AxisM D (mm P Q) :=
  fun i j => axial_sum fun k => (f i k).mul (g k j)
theorem AxisM.tr {ι : Type} {P : MF ι} (f : AxisM D P) : AxisM D (trp P) :=
  fun i j => f j i
theorem AxisM.restrict {ι : Type} {P : MF ι} (f : AxisM D P) (h : D' ⊆ D) :
    AxisM D' P := fun i j _ e => f i j (h e)

theorem Reg.centered (f : Reg (cyl S T R) a 2 F) (p : Fraction a) :
    Reg (cyl S T R) a 2 (F ∘ center) :=
  f.compTwo p ((Reg.const _ _ _ 0).axMapSubst (fun _ j => center_in j))

theorem center_axial (D : Set Y) (F : Scalar) : Axial D (F ∘ center) := fun _ _ => rfl

theorem center_partial (F : Scalar) (D : Set Y) (h : Smooth D (F ∘ center)) (i : Ix) :
    EqOn (X i (F ∘ center)) (fun _ => 0) D := by
  intro z e
  apply h.read _ e
  simp only [Function.comp_apply,center,space_line]
  exact hasDerivAt_const _ _

end Ricci5.Kummer.AxisChart
