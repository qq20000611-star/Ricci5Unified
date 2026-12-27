import Ricci5.KummerA1AxisAverage

/-! # Extension with one signed normal factor and with its square -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D' : Set Y}


def linearExt (u F : Scalar) := u * avg u moll F
def squareExt (u F : Scalar) := u * linearExt u F

theorem Sampling.linear (s : Sampling (cyl S T R) D' u) (p : Fraction a)
    (f : Reg D' a 2 F) : Reg (cyl S T R) a 3 (linearExt u F) := by
  have r := (s.toScale.reg p S T R 2).mul (s.avg_reg2 moll_weight p f)
  apply of_next p r.smooth r.b
  · exact s.ux_reg moll_weight f.smooth (fun _ k => s.avg_reg2 k p f)
  exact (s.u_reg1 moll_weight p f.dt).congr (s.u_dt moll_weight f.smooth).symm

theorem Sampling.square (s : Sampling (cyl S T R) D' u) (p : Fraction a)
    (f : Reg D' a 2 F) : Reg (cyl S T R) a 3 (squareExt u F) :=
  (s.toScale.reg p S T R 3).mul (s.linear p f)

theorem Sampling.square_dt (s : Sampling (cyl S T R) D' u) (p : Fraction a)
    (f : Reg D' a 2 F) : Reg (cyl S T R) a 2 (Dt (squareExt u F)) :=
  (s.uu_reg2 moll_weight p f.dt).congr (s.uu_dt moll_weight f.smooth).symm

theorem Scale.linear_zero (v : Scale u) (F : Scalar) (z : Y) :
    linearExt u F (axis z) = 0 := by simp [linearExt,v.onAxis]
theorem Scale.square_zero (v : Scale u) (F : Scalar) (z : Y) :
    squareExt u F (axis z) = 0 := by simp [squareExt,v.onAxis]

theorem Sampling.linear_dx (s : Sampling (cyl S T R) D' u) (f : Smooth D' F)
    (i : Ix) (j : z ∈ cyl S T R) :
    X i (linearExt u F) (axis z) = X i u 0 * F (axis z) := by
  have g : Smooth (cyl S T R) u := fun _ _ => s.smooth.contDiffAt
  rw [linearExt,X,g.pmul (s.smoothAvg moll_weight f) _ (axis_in j)]
  simp [s.onAxis,s.toScale.trace,X,show pd (some i) u (axis z) = _ from s.space i _]

end Ricci5.Kummer.AxisChart
