import Ricci5.KummerA1AxisBounds

/-! # Parabolic regularity under anchored integration -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {F G q Z : Scalar} {z y : Y} {a S T R L t b c d h : ℝ}


theorem Reg.primitive0 (f : Reg (cyl S T R) a 0 F) (p : Fraction a) :
    Reg (cyl S T R) a 0 (prim F) :=
  (sp_reg S T R p 0 0).mul (reg0 f.smooth.meanAxis ⟨f.b.mean_ax,f.h.mean_ax f.smooth⟩)

theorem Reg.primitive1 (f : Reg (cyl S T R) a 1 F) (p : Fraction a) :
    Reg (cyl S T R) a 1 (prim F) := by
  apply of_first p f.smooth.prim f.b.primitive
  · intro i
    by_cases v : i=0
    · subst i
      exact (f.compOne p (axis_subst _ _ _ p 2)).c.congr f.smooth.prim_x.symm
    exact (Reg.const _ a 0 0).c.congr ((prim_axial _ _).normal f.smooth.prim v).symm
  have g := sp_reg S T R p 1 0
  exact (g.tick (by decide)).mul ((f.tick (by decide)).mean_ax f.smooth) g.b f.b.mean_ax

theorem Reg.primitive2 (f : Reg (cyl S T R) a 2 F) (p : Fraction a) :
    Reg (cyl S T R) a 2 (prim F) := by
  apply of_next p f.smooth.prim f.b.primitive
  · intro i
    by_cases v : i=0
    · subst i
      exact ((f.axisTwo p).lower (by decide : 1 ≤ 2)).congr f.smooth.prim_x.symm
    exact (Reg.const _ a 1 0).congr ((prim_axial _ _).normal f.smooth.prim v).symm
  exact (f.dt.primitive0 p).congr f.smooth.prim_dt.symm

theorem Reg.primitive3 (f : Reg (cyl S T R) a 3 F) (p : Fraction a) :
    Reg (cyl S T R) a 3 (prim F) := by
  apply of_next p f.smooth.prim f.b.primitive
  · intro i
    by_cases v : i=0
    · subst i
      exact ((f.axisThree p).lower (by decide : 2 ≤ 3)).congr f.smooth.prim_x.symm
    exact (Reg.const _ a 2 0).congr ((prim_axial _ _).normal f.smooth.prim v).symm
  exact (f.dt.primitive1 p).congr f.smooth.prim_dt.symm

end Ricci5.Kummer.AxisChart
