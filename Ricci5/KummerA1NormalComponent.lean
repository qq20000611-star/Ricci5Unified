import Ricci5.KummerA1ProjectedJet
import Ricci5.KummerA1CrossJet

/-! # Extension of the normal coordinate components and their odd jets -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y}


def normalSum (A : MF N) (i : N) : Scalar :=
  fun z => ∑ j, linearExt (sp j.succ) (A i j) z
def normalComponent (A : MF N) (i : N) := symPart (-1) (normalSum A i)

theorem Margin.reg_normalSum (m : Margin S L U r) (p : Fraction a)
    (f : RM (cyl S T L) a 2 A) (i : N) :
    Reg (cyl U T r) a 3 (normalSum A i) :=
  reg_sum (fun j : N => (m.sampling (normal_scale j.succ_ne_zero) T).linear p (f i j))

theorem Margin.reg_normal (m : Margin S L U r) (p : Fraction a)
    (f : RM (cyl S T L) a 2 A) (i : N) :
    Reg (cyl U T r) a 3 (normalComponent A i) :=
  (m.reg_normalSum p f i).symPart3 p _

@[simp] theorem normal_zero_axis (A : MF N) (i : N) (z : Y) :
    normalComponent A i (axis z) = 0 := symPart_odd _ _

theorem Margin.normalSum_x (m : Margin S L U r) (p : Fraction a)
    (f : RM (cyl S T L) a 2 A) (i j : N) (e : z ∈ cyl U T r) :
    X j.succ (normalSum A i) (axis z) = A i j (axis z) := by
  have h (l : N) := m.sampling (normal_scale l.succ_ne_zero) T
  have g (l : N) : Smooth (cyl U T r) (linearExt (sp l.succ) (A i l)) :=
    ((h l).linear p (f i l)).smooth
  refine (pd_sum Finset.univ (fun l _ => g l) _ (axis_in e)).trans ?_
  have d (l : N) : pd (some j.succ) (linearExt (sp l.succ) (A i l)) (axis z) =
      (if j=l then 1 else 0) * A i l (axis z) := by
    simpa [X,unit] using (h l).linear_dx (f i l).smooth j.succ e
  simp [d,ite_mul]

theorem Margin.normal_x (m : Margin S L U r) (p : Fraction a)
    (f : RM (cyl S T L) a 2 A) (i j : N) (e : z ∈ cyl U T r) :
    X j.succ (normalComponent A i) (axis z) = A i j (axis z) := by
  rw [normalComponent,(m.reg_normalSum p f i).smooth.symPart_x (axis_in e)]
  simpa using m.normalSum_x p f i j e

end Ricci5.Kummer.AxisChart
