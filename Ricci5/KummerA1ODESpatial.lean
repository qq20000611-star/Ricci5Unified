import Ricci5.KummerA1ODETime

/-! # Axial parallel transport and its full parabolic bounds -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {A B V W : N → Scalar} {M L : N → N → Scalar} {F G : Scalar}
  {z y : Y} {S T R r a C : ℝ}


theorem LinearData.anchor (h : LinearData S T R a M V) (i : N)
    (e : z ∈ cyl S T R) (u : sp 0 z = 0) : endpoint M V i z = V i z := by
  rw [h.ode i e]
  simp [prim,u]

theorem LinearData.deriv (h : LinearData S T R a M V) (i : N) :
    EqOn (X 0 (endpoint M V i)) (act M (endpoint M V) i) (cyl S T R) := by
  intro z e
  have g := smooth_act h.smooth h.end_smooth i
  rw [X,pd_congr (h.ode i) _ e,(h.v i).padd g.prim _ e,Pi.add_apply,
    show pd (some 0) (V i) z = 0 from h.constant i e,
    show pd (some 0) (prim _) z = _ from g.prim_x e,zero_add,Function.comp_apply]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg₂ (· * ·) (h.axisMatrix i j e).symm (h.axial j e).symm

theorem LinearData.reg1 (h : LinearData S T R a M V) (p : Fraction a) (i : N) :
    Reg (cyl S T R) a 1 (endpoint M V i) := by
  have f := h.c0 p i
  have d := (reg_act (fun i j => (h.matrix i j).lower (Nat.zero_le _)) (h.c0 p) i).congr
    (h.deriv i).symm
  exact AxisChart.reg1 f.smooth f.c
    (tick_of_dt p (cyl_convex _ _ _) f.smooth f.b (h.reg_t p i).b)
    (fun j => ((h.axial i).allX f.smooth d j).c)

theorem LinearData.reg2 (h : LinearData S T R a M V) (p : Fraction a) (i : N) :
    Reg (cyl S T R) a 2 (endpoint M V i) := by
  have d := (reg_act (fun i j => (h.matrix i j).lower (by decide : 1 ≤ 2))
    (h.reg1 p) i).congr (h.deriv i).symm
  exact of_next p (h.end_smooth i) (h.c0 p i).b
    ((h.axial i).allX (h.end_smooth i) d) (h.reg_t p i)

theorem LinearData.regX (h : LinearData S T R a M V) (p : Fraction a) (i : N) :
    Reg (cyl S T R) a 2 (X 0 (endpoint M V i)) :=
  (reg_act h.matrix (h.reg2 p) i).congr (h.deriv i).symm

end Ricci5.Kummer.AxisChart
