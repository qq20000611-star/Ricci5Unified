import Ricci5.KummerA1SmallRadius

/-! # A uniformly invertible spatial differential throughout the patch -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


structure RegularChart (S T R L a : ℝ) (G : MF Ix) (Z : Scalar) (A : MF N) (φ : Position) :
    Prop extends Chart S T R L a G Z A φ where
  metric : Invariant (cyl S T L) a 2 (pulled G φ)

theorem RegularChart.restrict (h : RegularChart S T R L a G Z A φ) (v : r ≤ L) :
    RegularChart S T R r a G Z A φ :=
  ⟨h.toChart.restrict v,h.metric.restrict (smaller le_rfl v)⟩

theorem regular_chart (p : Fraction a) (v : 0 < R) (u : S < U)
    (g : Invariant (cyl S T R) a 3 G) :
    ∃ L, 0 < L ∧ L ≤ 1 ∧ ∃ Z A φ, RegularChart U T R L a G Z A φ := by
  obtain ⟨b,c,r,Z,A,φ,h⟩ := seed_exists p v u g
  obtain ⟨d,l,f,q⟩ := h.chart v c
  obtain ⟨L,j,k,m⟩ := q.elliptic p l
  exact ⟨L,j,k.trans (f.trans r),Z,A,φ,q.restrict k,m⟩

def leftJac (G : MF Ix) (φ : Position) :=
  mm (mi (pulled G φ)) (mm (trp (jac φ)) (substitute G φ))

theorem RegularChart.left (h : RegularChart S T R L a G Z A φ) (e : z ∈ cyl S T L) :
    mat (leftJac G φ) z * mat (jac φ) z = 1 := by
  rw [leftJac,mat_mm,Matrix.mul_assoc]
  exact h.metric.toMetricData.left e

theorem RegularChart.inverse (h : RegularChart S T R L a G Z A φ) (p : Fraction a) :
    RM (cyl S T L) a 2 (mi (jac φ)) := by
  have r : RM (cyl S T L) a 2 (substitute G φ) := fun i j =>
    ((h.axes.ambient.reg i j).compThree p h.toChart.subst).lower (by decide)
  exact (h.metric.toMetricData.inverse.mul (h.jet.jac_reg.tr.mul r)).congr
    (fun _ e => (Matrix.inv_eq_left_inv (h.left e)).symm)

theorem RegularChart.jleft (h : RegularChart S T R L a G Z A φ) (e : z ∈ cyl S T L) :
    (mat (jac φ) z)⁻¹ * mat (jac φ) z = 1 := by
  rw [Matrix.inv_eq_left_inv (h.left e),h.left e]
theorem RegularChart.jright (h : RegularChart S T R L a G Z A φ) (e : z ∈ cyl S T L) :
    mat (jac φ) z * (mat (jac φ) z)⁻¹ = 1 := mul_eq_one_comm.mp (h.jleft e)

end Ricci5.Kummer.AxisChart
