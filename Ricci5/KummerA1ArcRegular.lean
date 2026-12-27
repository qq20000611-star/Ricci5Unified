import Ricci5.KummerA1ArcSpeed

/-! # Sharp mixed regularity of the inverse arclength and its slope -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {F G q Z : Scalar} {z y : Y} {a S T R L t b c d h : ℝ}


theorem Axial.allX {k : ℕ} (h : Axial (cyl S T R) F) (f : Smooth (cyl S T R) F)
    (r : Reg (cyl S T R) a k (X 0 F)) (i : Ix) : Reg (cyl S T R) a k (X i F) := by
  by_cases n : i=0
  · exact n.symm ▸ r
  exact (Reg.const _ _ _ 0).congr (h.normal f n).symm

theorem Arc.regT (g : Arc S T R L q Z) (f : Reg (cyl S T R) a 3 q) (p : Fraction a) :
    Reg (cyl S T L) a 1 (Dt Z) :=
  ((g.high f p (f.dt.primitive1 p)).neg.div (g.high f p (f.lower (by decide)))
    g.pos_q.away).congr g.dt.symm

theorem Arc.reg2 (g : Arc S T R L q Z) (f : Reg (cyl S T R) a 3 q) (p : Fraction a) :
    Reg (cyl S T L) a 2 Z :=
  of_next p g.smooth g.bdd (g.axial.allX g.smooth
    (((g.high f p (f.lower (by decide))).inv g.pos_q.away).congr g.dx.symm))
    ((g.regT f p).lower (Nat.zero_le _))

theorem Arc.reg3 (g : Arc S T R L q Z) (f : Reg (cyl S T R) a 3 q) (p : Fraction a) :
    Reg (cyl S T L) a 3 Z := by
  have h : Reg (cyl S T L) a 2 (atZ Z q) :=
    (f.lower (by decide : 2 ≤ 3)).compTwo p ((g.reg2 f p).axMapSubst g.maps)
  exact of_next p g.smooth g.bdd
    (g.axial.allX g.smooth ((h.inv g.pos_q.away).congr g.dx.symm)) (g.regT f p)

theorem Arc.subst (g : Arc S T R L q Z) (f : Reg (cyl S T R) a 3 q) (p : Fraction a) :
    Subst (cyl S T L) (cyl S T R) a 3 (axMap Z) := (g.reg3 f p).axMapSubst g.maps

theorem Arc.regX (g : Arc S T R L q Z) (f : Reg (cyl S T R) a 3 q) (p : Fraction a) :
    Reg (cyl S T L) a 3 (X 0 Z) :=
  ((f.compThree p (g.subst f p)).inv g.pos_q.away).congr g.dx.symm

theorem Arc.slope (g : Arc S T R L q Z) (f : B (cyl S T R) q) :
    Positive (cyl S T L) (X 0 Z) := by
  obtain ⟨m,h,k⟩ := g.pos_q.inv (f.compose g.maps)
  exact ⟨m,h,fun z j => by rw [g.dx j]; exact k _ j⟩

def w₀ (Z : Scalar) := Dt Z / X 0 Z

theorem Arc.drift (g : Arc S T R L q Z) (f : Reg (cyl S T R) a 3 q) (p : Fraction a) :
    Reg (cyl S T L) a 1 (w₀ Z) :=
  (g.regT f p).div ((g.regX f p).lower (by decide)) (g.slope f.b).away

end Ricci5.Kummer.AxisChart
