import Ricci5.KummerA1AxisFlat

/-! # Equivariance of the chart implies reflection symmetry of the pullback -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


theorem Equivariant.lift_map (h : Equivariant D φ) (e : z ∈ D) :
    lift φ (mirror z) = mirror (lift φ z) := by
  rw [mirror_eq (lift φ z)]
  exact Prod.ext (by simp [lift,mirror_eq]) (h.point e)

theorem Equivariant.jacobian (h : Equivariant (cyl S T R) φ) (g : smoothMap (cyl S T R) φ) :
    Isometric (cyl S T R) (jac φ) := by
  intro i j
  rw [mul_comm]
  exact (h i).dx (g.part _) j

theorem Isometric.tr (h : Isometric D G) : Isometric D (trp G) := by
  intro i j
  rw [mul_comm]
  exact h j i

theorem Isometric.mul (h : Isometric D G) (v : Isometric D H) : Isometric D (mm G H) := by
  intro i j z e
  have r : mat (mm G H) (mirror z) = twist (mat (mm G H) z) := by
    rw [mat_mm,mat_mm,h.mat_eq e,v.mat_eq e,twist_mul]
  exact congrArg (fun m => m i j) r

theorem Chart.iso (h : Chart S T R L a G Z A φ) : Isometric (cyl S T L) (pulled G φ) := by
  have p := h.jet.equivariant.jacobian h.jet.map
  have r : Isometric (cyl S T L) (substitute G φ) := by
    intro i j z e
    rw [substitute,Function.comp_apply,Function.comp_apply,h.jet.equivariant.lift_map e]
    exact h.axes.ambient.iso i j _ (h.maps e)
  exact (p.tr.mul r).mul p

theorem AxisFlat.conn_zero (f : AxisFlat D H) (e : z ∈ D) (l i j : Ix) :
    gamma H l i j (axis z) = 0 := by simp [gamma_eq,firstKind,f.dx e]

end Ricci5.Kummer.AxisChart
