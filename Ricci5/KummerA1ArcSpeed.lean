import Ricci5.KummerA1ArcDerivative

/-! # Uniform time speed and first derivative bounds of the inverse coordinate -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {F G q Z : Scalar} {z y : Y} {a S T R L t b c d h : ℝ}


theorem Arc.bdd (g : Arc S T R L q Z) : B (cyl S T L) Z :=
  B.of_bound (C:=R) (fun _ j => (g.small _ j).le)

theorem Arc.x_b (g : Arc S T R L q Z) (i : Ix) : B (cyl S T L) (X i Z) := by
  by_cases n : i=0
  · subst i; exact g.pos_q.away.b.congr g.dx.symm
  exact (B.const _ _).congr (g.axial.normal g.smooth n).symm

theorem Arc.t_b (g : Arc S T R L q Z) (f : Reg (cyl S T R) a 3 q) :
    B (cyl S T L) (Dt Z) := by
  have v := f.dt.b.primitive.compose g.maps
  refine (((B.const _ (-1)).mul v).mul g.pos_q.away.b).congr (fun z j => ?_)
  rw [g.dt j]
  simp [div_eq_mul_inv,atZ]

theorem Arc.speed (g : Arc S T R L q Z) (f : Reg (cyl S T R) a 3 q) :
    Speed (cyl S T L) (axMap Z) := by
  obtain ⟨C,c,h⟩ := raw_speed (cyl_convex _ _ _) g.smooth g.x_b (g.t_b f)
  refine ⟨C,c,fun z j y k => ?_⟩
  rw [axMap,axMap,←axis_sub,axis_norm]
  exact h z j y k

theorem Arc.low (g : Arc S T R L q Z) (f : Reg (cyl S T R) a 3 q)
    (p : Fraction a) (l : Reg (cyl S T R) a 0 F) :
    Reg (cyl S T L) a 0 (atZ Z F) :=
  reg0 (l.smooth.compose g.smooth.pinMap g.maps) (l.c.compose g.maps (g.speed f) p)

theorem Arc.x0 (g : Arc S T R L q Z) (f : Reg (cyl S T R) a 3 q)
    (p : Fraction a) (i : Ix) : Reg (cyl S T L) a 0 (X i Z) := by
  by_cases n : i=0
  · subst i
    exact ((g.low f p (f.lower (Nat.zero_le _))).inv g.pos_q.away).congr g.dx.symm
  exact (Reg.const _ _ _ 0).congr (g.axial.normal g.smooth n).symm

theorem Arc.high (g : Arc S T R L q Z) (f : Reg (cyl S T R) a 3 q)
    (p : Fraction a) (l : Reg (cyl S T R) a 1 F) :
    Reg (cyl S T L) a 1 (atZ Z F) := by
  refine reg1 (l.smooth.compose g.smooth.pinMap g.maps) (l.c.compose g.maps (g.speed f) p)
    (pull_tick l g.maps (g.speed f) p) (fun i => ?_)
  exact ((g.x0 f p i).mul (g.low f p (l.dx 0))).c.congr (fun z j => by
    rw [X,pin_chain l.smooth g.smooth g.maps _ j]
    simp [clockUnit,X])

end Ricci5.Kummer.AxisChart
