import Ricci5.KummerA1Centered

/-! # The normal transport generator in arclength coordinates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y}


def generator (G : MF Ix) (Z : Scalar) : MF N :=
  fun i j => -(X 0 Z) * atZ Z (gamma G i.succ 0 j.succ)

theorem Arc.normal_axial {F : Scalar} (v : Arc S T R L F Z) (G : MF Ix) :
    AxisM (cyl S T L) (normalMetric G Z) := fun _ _ => atZ_axial v.axial _

theorem Arc.generator_axial {F : Scalar} (v : Arc S T R L F Z) (G : MF Ix) :
    AxisM (cyl S T L) (generator G Z) :=
  fun _ _ => (v.axial.tangent v.smooth (i:=some 0) (Or.inl rfl)).neg.mul
    (atZ_axial v.axial _)

theorem MetricData.generator_reg (g : MetricData (cyl S T R) a 3 G)
    (p : Fraction a) (v : Arc S T R L (density G) Z) :
    RM (cyl S T L) a 2 (generator G Z) := by
  intro i j
  exact ((v.regX g.density_reg p).lower (by decide : 2 ≤ 3)).neg.mul
    ((g.connection 0 i.succ j.succ).compTwo p
      ((v.subst g.density_reg p).lower (by decide)))

theorem pin_x {q : Scalar} (v : Arc S T R L q Z) (f : Smooth (cyl S T R) F)
    (e : z ∈ cyl S T L) :
    X 0 (atZ Z F) z = X 0 Z z * atZ Z (X 0 F) z := by
  rw [X,pin_chain f v.smooth v.maps _ e]
  simp [clockUnit,X]

theorem fixed_point (Z : Scalar) (z : Y) :
    axis (lift (axMap Z) z) = lift (axMap Z) z :=
  pin_axis z.1 (Z z)

theorem generator_eq (G : MF Ix) (Z : Scalar) (i j : N) (z : Y) :
    generator G Z i j z = -X 0 Z z * gamma G i.succ 0 j.succ (lift (axMap Z) z) := rfl

end Ricci5.Kummer.AxisChart
