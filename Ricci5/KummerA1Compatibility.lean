import Ricci5.KummerA1Connection

/-! # Metric compatibility in matrix and component form -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {G H P Q A : MF Ix} {D D' : Set Y} {k : ℕ} {a S T R : ℝ}
  {z y : Y} {i j l m : Ix} {F : Scalar}


variable [OpenD D]

theorem Sym.kind_sum (s : Sym D G) (i : Ix) (e : z ∈ D) :
    mat (MX i G) z = (mat (firstKind G i) z)ᵀ + mat (firstKind G i) z := by
  apply Matrix.ext
  intro j l
  have d (r v w) : X r (G v w) z = X r (G w v) z := s.d _ _ e v w
  simp only [Matrix.add_apply,Matrix.transpose_apply,mat_apply,firstKind,MX,MD]
  change X i (G j l) z = _
  rw [d i l j,d j l i,d l j i]
  ring

theorem MetricData.compatible (g : MetricData D a k G) (i : Ix) (e : z ∈ D) :
    mat (MX i G) z =
      (mat (conn G i) z)ᵀ * mat G z + mat G z * mat (conn G i) z := by
  rw [g.sym.kind_sum _ e,←g.lower_conn i e,Matrix.transpose_mul,g.sym.tr e]

theorem MetricData.compatible_ij (g : MetricData D a k G) (i j l : Ix) (e : z ∈ D) :
    X i (G j l) z =
      (∑ r, gamma G r i j z * G r l z) + (∑ r, G j r z * gamma G r i l z) := by
  have h := congrArg (fun m => m j l) (g.compatible i e)
  exact h

theorem MetricData.lower_ij (g : MetricData D a k G) (i j l : Ix) (e : z ∈ D) :
    (∑ r, G j r z * gamma G r i l z) =
      (1/2) * (X i (G j l) z + X l (G j i) z - X j (G i l) z) :=
  congrArg (fun m => m j l) (g.lower_conn i e)

end Ricci5.Kummer.AxisChart
