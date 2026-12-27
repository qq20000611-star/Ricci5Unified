import Ricci5.KummerA1NormalComponent
import Ricci5.KummerA1SecondNormal

/-! # Extending a symmetric normal Hessian with vanishing value and gradient -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y}


def qterm (A : MF N) (k : N × N) := crossExt (k.1.succ) (k.2.succ) (A k.1 k.2)
def qsum (A : MF N) : Scalar := fun z => ∑ k : N × N, qterm A k z
def radialPart (A : MF N) : Scalar := fun z => (1/2)*qsum A z
def correction (A : MF N) := symPart 1 (radialPart A)

theorem Margin.qterm (m : Margin S L U r) (p : Fraction a)
    (g : RM (cyl S T L) a 2 A) (k : N × N) :
    Extra (cyl U T r) a (AxisChart.qterm A k) :=
  m.cross k.1.succ_ne_zero k.2.succ_ne_zero p (g _ _)

theorem Margin.qsum_reg (m : Margin S L U r) (p : Fraction a)
    (g : RM (cyl S T L) a 2 A) :
    Extra (cyl U T r) a (qsum A) := extra_sum (m.qterm p g)

theorem Margin.radial (m : Margin S L U r) (p : Fraction a)
    (g : RM (cyl S T L) a 2 A) :
    Extra (cyl U T r) a (radialPart A) := (m.qsum_reg p g).smul (1/2)

theorem Margin.correction_reg (m : Margin S L U r) (p : Fraction a)
    (g : RM (cyl S T L) a 2 A) :
    Extra (cyl U T r) a (correction A) := (m.radial p g).reflect p 1

@[simp] theorem correction_zero (A : MF N) (z : Y) : correction A (axis z) = 0 := by
  rw [correction,symPart_even,radialPart,qsum]
  have h (k : N × N) : qterm A k (axis z) = 0 :=
    cross_zero k.1.succ_ne_zero k.2.succ_ne_zero _ _
  simp [h]

theorem Margin.radial_x (m : Margin S L U r) (p : Fraction a) (g : RM (cyl S T L) a 2 A)
    (i : Ix) (e : z ∈ cyl U T r) : X i (radialPart A) (axis z) = 0 := by
  have h := (m.qsum_reg p g).reg.smooth
  unfold radialPart
  rw [X,h.pscale _ _ (axis_in e)]
  have d := pd_sum Finset.univ (fun k _ => (m.qterm p g k).reg.smooth) (some i) (axis_in e)
  unfold qsum
  rw [d,Finset.sum_eq_zero,mul_zero]
  exact fun k _ => m.cross_dx k.1.succ_ne_zero k.2.succ_ne_zero p (g k.1 k.2) i e

theorem Margin.correction_x (m : Margin S L U r) (p : Fraction a)
    (g : RM (cyl S T L) a 2 A) (i : Ix) (e : z ∈ cyl U T r) :
    X i (correction A) (axis z) = 0 := by
  rw [correction,(m.radial p g).reg.smooth.symPart_x (axis_in e)]
  simp [symPart,m.radial_x p g i e]

end Ricci5.Kummer.AxisChart
