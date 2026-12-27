import Ricci5.KummerA1RegularChart

/-! # Comparison with the differential at the center of each time slice -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


def adjusted (φ : Position) (i : Ix) : Scalar := fun z =>
  ∑ j, mi (jac φ) i j (center z) * part φ j z
def deviation (φ : Position) (i : Ix) := adjusted φ i - sp i

theorem RegularChart.adjusted_reg (h : RegularChart S T R L a G Z A φ) (p : Fraction a)
    (i : Ix) : Reg (cyl S T L) a 2 (adjusted φ i) :=
  reg_sum (fun j => ((h.inverse p i j).centered p).mul ((h.jet.regular j).lower (by decide)))

theorem RegularChart.deviation_reg (h : RegularChart S T R L a G Z A φ) (p : Fraction a)
    (i : Ix) : Reg (cyl S T L) a 2 (deviation φ i) :=
  (h.adjusted_reg p i).sub (sp_reg _ _ _ p 2 _)

theorem RegularChart.adjusted_x (h : RegularChart S T R L a G Z A φ) (p : Fraction a)
    (e : z ∈ cyl S T L) (j i : Ix) :
    X j (adjusted φ i) z = ((mat (jac φ) (center z))⁻¹ * mat (jac φ) z) i j := by
  apply (h.adjusted_reg p i).smooth.read _ e
  rw [Matrix.mul_apply]
  unfold adjusted
  apply HasDerivAt.fun_sum (A:=fun r s => mi (jac φ) i r (center (line z (dir (some j)) s)) *
    part φ r (line z (dir (some j)) s))
  intro r _
  have b (s) : center (line z (dir (some j)) s) = center z := by simp [center,space_line]
  simp only [b]
  exact ((h.jet.regular r).smooth.along (some j) e).const_mul _

theorem RegularChart.deviation_center (h : RegularChart S T R L a G Z A φ) (p : Fraction a)
    (e : z ∈ cyl S T L) (j i : Ix) : X j (deviation φ i) (center z) = 0 := by
  have d := (h.adjusted_reg p i).smooth.psub (sp_reg S T L p 2 i).smooth
    (some j) (center_in e)
  have b : center (center z) = center z := rfl
  rw [deviation,X,d,Pi.sub_apply,pd_sp,
    show pd (some j) (adjusted φ i) (center z) = _ from h.adjusted_x p (center_in e) j i,
    b,h.jleft (center_in e)]
  simp [unit,Matrix.one_apply,eq_comm]

end Ricci5.Kummer.AxisChart
