import Ricci5.EguchiHansonShellWeights

/-! The projected right hand side in material coordinates. Two adjacent
shells cover the commutator. The slow derivatives enter with orders one
and two. Only the differential moment identity is input at matrix level. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments Ricci5.PeriodMoments
open scoped Matrix.Norms.Operator
namespace ShellTests
variable {h1 : (0:ℝ)<1}

variable {P : Type*} [PseudoMetricSpace P] {S : Set P} {α Q W : ℝ}


variable {C X Y L : ℝ} {e : DyadicError} {n : ℕ}
  {lam : P → Ricci5.PeriodMoments.Coeff}

structure PhysicalBox (h1 : (0:ℝ)<1) (S : Set P) (α C L X Y : ℝ) (e : DyadicError)
    (n : ℕ) (lam : P → Ricci5.PeriodMoments.Coeff) where
  gram : AxialGram h1 S α L
  slow : e.slow n≤1
  source : ∀ j, Weighted (e.positive n) S α j C 1 (Y*ratio e.σ^j)
  motion : ∀ j, Weighted (e.positive n) S α j C ((e.slow n)^2) (X*ratio e.σ^j)
  cross : ∀ j, Weighted (e.positive n) S α j C (2*e.slow n) (X*ratio e.σ^j)
  adjoint : ∀ j, Adjoint S α C X e n j
  last : ℕ
  inner : Edge S α C X e n last
  outer : Edge S α C X e n (last+1)
  equation : ∀ x∈S, (gram.A x).mulVec (lam x)=
    -((∑' j, (source j).projection x)+
       (∑' j, ((motion j).projection x+(cross j).projection x))+
       (∑' j, (adjoint j).projection x)+(inner.projection x+outer.projection x))

namespace PhysicalBox

def moments (p : PhysicalBox h1 S α C L X Y e n lam)
    (hC : 0≤C) (hX : 0≤X) (hY : 0≤Y) :
    MomentBox S α (3*cost C) (2/mass h1) (36*mass h1*L) X Y e n lam where
  A := p.gram.A
  source j := (p.source j).projection
  motion j x := (p.motion j).projection x+(p.cross j).projection x
  defect j := (p.adjoint j).projection
  commutator x := p.inner.projection x+p.outer.projection x
  rhs := p.equation
  nonsingular := p.gram.nonsingular
  inverse := p.gram.inverse
  gram := p.gram.norm_diff
  data j := by
    have r := ratio_pos e.σ
    have c := cost_nn C
    apply (weighted_bound (p.source j) hC zero_le_one (by positivity)).mono
    linarith only [show 0≤cost C*Y*ratio e.σ^j by positivity]
  moving j := add_motion hC hX (e.slow_nn n) p.slow (p.motion j) (p.cross j)
    (pow_nonneg (ratio_pos e.σ).le j)
  adjoint j := by
    apply (adjoint_bound (p.adjoint j) hC hX).mono
    linarith only [mul_nonneg (mul_nonneg (cost_nn C) hX) (e.weight_nn n j)]
  edge := by
    apply ((edge_bound p.inner hC hX).add (edge_bound p.outer hC hX)).mono
    linarith only [mul_nonneg (mul_nonneg (cost_nn C) hX) (e.edge_nn n)]

theorem estimate (p : PhysicalBox h1 S α C L X Y e n lam)
    (hC : 0≤C) (hX : 0≤X) (hY : 0≤Y) (hL : 0≤L) :
    BoxBound S α lam
      (projectionConstant e (3*cost C) (2/mass h1) (36*mass h1*L)*(Y+e.error n*X)) := by
  have m := mass_pos h1
  have k := cost_nn C
  exact (p.moments hC hX hY).estimate (by positivity) (by positivity) (by positivity) hX

end PhysicalBox

end ShellTests

end Ricci5.EguchiHanson.Link
