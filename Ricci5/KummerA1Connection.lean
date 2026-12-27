import Ricci5.KummerA1Metric

/-! # The coordinate Levi-Civita connection and its regularity -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {G H P Q A : MF Ix} {D D' : Set Y} {k : ℕ} {a S T R : ℝ}
  {z y : Y} {i j l m : Ix} {F : Scalar}


def firstKind (G : MF Ix) (i : Ix) : MF Ix := fun l j z =>
  (1/2) * (X i (G l j) z + X j (G l i) z - X l (G i j) z)

def conn (G : MF Ix) (i : Ix) : MF Ix := mm (mi G) (firstKind G i)
abbrev gamma (G : MF Ix) (l i j : Ix) := conn G i l j

theorem gamma_eq (G : MF Ix) (l i j : Ix) (z : Y) :
    gamma G l i j z = ∑ m, mi G l m z * firstKind G i m j z := rfl

theorem RM.first (g : RM D a (k+1) G) [OpenD D] (i : Ix) :
    RM D a k (firstKind G i) :=
  fun l j => ((((g l j).dx i).add ((g l i).dx j)).sub ((g i j).dx l)).smul (1/2)

variable [OpenD D]

theorem MetricData.connection (g : MetricData D a (k+1) G) (i : Ix) : RM D a k (conn G i) :=
  (g.inverse.lower (Nat.le_succ _)).mul (g.reg.first i)

theorem MetricData.lower_conn (g : MetricData D a k G) (i : Ix) (e : z ∈ D) :
    mat G z * mat (conn G i) z = mat (firstKind G i) z := by
  rw [conn,mat_mm,mat_mi,←Matrix.mul_assoc,g.right e,Matrix.one_mul]

theorem Sym.d (s : Sym D G) (d : Dir) : Sym D (MD d G) :=
  fun _ e i j => pd_congr (F:=G i j) (G:=G j i) (fun _ p => s _ p i j) d e

theorem Sym.first (s : Sym D G) (l i j : Ix) (e : z ∈ D) :
    firstKind G i l j z = firstKind G j l i z := by
  have d : X l (G i j) z = X l (G j i) z := s.d _ _ e i j
  simp only [firstKind,d,add_comm]

theorem Sym.torsion (s : Sym D G) (l i j : Ix) (e : z ∈ D) :
    gamma G l i j z = gamma G l j i z := by
  rw [gamma_eq,gamma_eq]
  exact Finset.sum_congr rfl (fun m _ => congrArg _ (s.first m i j e))

end Ricci5.Kummer.AxisChart
