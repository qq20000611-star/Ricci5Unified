import Ricci5.KummerA1Quadratic

/-! # Exact prescribed transverse second derivatives after symmetrization -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y}


theorem Margin.sub (m : Margin S L U r) (z : Y) (e : z ∈ cyl U T r) : z ∈ cyl S T L :=
  smaller (by linarith [m.1,sq_nonneg r]) (by linarith [m.2,positive_radius e]) e

theorem Margin.part_xx (m : Margin S L U r) (p : Fraction a)
    (g : RM (cyl S T L) a 2 A) (i j : N) (e : z ∈ cyl U T r) :
    X i.succ (X j.succ (qsum A)) (axis z) = A i j (axis z) + A j i (axis z) := by
  refine (pd2_sum Finset.univ (fun k _ => (m.qterm p g k).reg.smooth) _ _
    (axis_in e)).trans ?_
  have d (k : N × N) := m.cross_dxx k.1.succ_ne_zero k.2.succ_ne_zero p
    (g k.1 k.2) i.succ j.succ e
  unfold X at d
  simp only [AxisChart.qterm,d,Fintype.sum_prod_type,add_mul,Finset.sum_add_distrib]
  simp [unit,ite_mul,mul_ite]

theorem Margin.correction_xx (m : Margin S L U r) (p : Fraction a)
    (g : RM (cyl S T L) a 2 A) (s : Sym (cyl S T L) A)
    (i j : N) (e : z ∈ cyl U T r) :
    X i.succ (X j.succ (correction A)) (axis z) = A i j (axis z) := by
  rw [correction,(m.radial p g).reg.smooth.symPart_xx (axis_in e)]
  simp only [sign_succ,one_mul,neg_mul,neg_neg,symPart_even]
  unfold radialPart
  have r₁ : X i.succ (X j.succ (fun z => (1/2)*qsum A z)) (axis z) =
      (1/2) * X i.succ (X j.succ (qsum A)) (axis z) :=
    (m.qsum_reg p g).reg.smooth.scale2 _ _ _ (axis_in e)
  rw [r₁,m.part_xx p g i j e,s _ (axis_in (m.sub _ e)) j i]
  ring

end Ricci5.Kummer.AxisChart
