import Ricci5.KummerA1Construct

/-! # The constructed coordinate field realizes all prescribed jets -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


theorem Axes.construct_zero (d : Axes S T R L a G Z A) (p : Fraction a)
    (m : Margin S L U r) (e : z ∈ cyl U T r) (j : N) :
    jac (construct G Z A) 0 j.succ (axis z) = 0 := by
  have f := d.arc.smooth.restrict (D':=cyl U T r) (fun _ h => m.sub _ h)
  have b := (m.correction_reg p (d.regB p)).reg.smooth
  have h := d.arc.axial.normal d.arc.smooth j.succ_ne_zero (axis_in (m.sub _ e))
  rw [jac,construct0,X,f.padd b _ (axis_in e),Pi.add_apply]
  exact (congrArg₂ (· + ·) h (m.correction_x p (d.regB p) j.succ e)).trans (add_zero _)

theorem Axes.construct_xx (d : Axes S T R L a G Z A) (p : Fraction a)
    (m : Margin S L U r) (e : z ∈ cyl U T r) (i j : N) :
    X i.succ (X j.succ (part (construct G Z A) 0)) (axis z) = secondNormal G Z A i j z := by
  have f := d.arc.smooth.restrict (D':=cyl U T r) (fun _ h => m.sub _ h)
  have b := (m.correction_reg p (d.regB p)).reg.smooth
  have n := d.arc.axial.normal d.arc.smooth j.succ_ne_zero
  have h : pd (some i.succ) (pd (some j.succ) Z) (axis z) = 0 :=
    (pd_congr n _ (axis_in (m.sub _ e))).trans (by rw [pd_constant])
  rw [construct0,X,X,f.add2 b _ _ (axis_in e),h,zero_add]
  exact (m.correction_xx p (d.regB p) d.symB i j e).trans (d.axialB i j (m.sub _ e)).symm

theorem Axes.adapted (d : Axes S T R L a G Z A) (p : Fraction a)
    (m : Margin S L U r) :
    Adapted (cyl U T r) a G Z A (construct G Z A) := by
  have b := m.correction_reg p (d.regB p)
  have v : cyl U T r ⊆ cyl S T L := fun _ e => m.sub _ e
  refine ⟨⟨fun _ e => d.construct_axis (v e),fun _ e => d.construct_zero p m e,?_⟩,
    fun i _ e => d.construct_equivariant i _ (v e),?_,?_,fun _ e => d.construct_xx p m e⟩
  · intro z e i j
    rw [jac,constructN,m.normal_x p d.regular i j e]
    exact (d.axial i j (v e)).symm
  · intro i
    cases i using Fin.cases with
    | zero => rw [construct0]; exact ((d.regZ p).restrict v).add b.reg
    | succ j => rw [constructN]; exact m.reg_normal p d.regular j
  rw [construct0,add_sub_cancel_left]
  exact b

end Ricci5.Kummer.AxisChart
