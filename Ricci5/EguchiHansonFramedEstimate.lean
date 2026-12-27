import Ricci5.CapInsertionBasis
import Ricci5.CapVaryingBasis
import Ricci5.EguchiHansonMaterialShells

/-! Projection on the material PDE with recombined tests and separately
recombined insertions. The constant does not involve the change of
test basis. -/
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

open Ricci5.PeriodMoments.Material
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {C X Y L K D : ℝ} {e : DyadicError} {n : ℕ} {lam : P → Ricci5.PeriodMoments.Coeff}

def frameConstant (h1 : (0:ℝ)<1) (e : DyadicError) (C L K D : ℝ) :=
  (K+K^2*D)*projectionConstant e (3*cost C) (2/mass h1) (36*mass h1*L)

theorem frameConstant_nn (h1 : (0:ℝ)<1) (e : DyadicError) (C : ℝ)
    (hL : 0≤L) (hK : 0≤K) (hD : 0≤D) : 0≤frameConstant h1 e C L K D := by
  have k := cost_nn C
  have m := mass_pos h1
  exact mul_nonneg (by positivity) (projectionConstant_nonneg e
    (by positivity) (by positivity) (by positivity))

theorem Shells.framed_estimate (p : Shells h1 S α C L X Y e n)
    (B : InsertionBasis S α K D)
    (models : ∀ x∈S, ∃ s : FramedSlice E (chartVol (e.positive n)) (B.V x) (lam x),
      p.Models x s.converted)
    (hC : 0≤C) (hX : 0≤X) (hY : 0≤Y) (hL : 0≤L) (hK : 0≤K) (hD : 0≤D) :
    BoxBound S α lam (frameConstant h1 e C L K D*(Y+e.error n*X)) := by
  have d : ∀ x∈S, ∃ s : Slice E (chartVol (e.positive n)) (B.localCoeff lam x),
      p.Models x s := by
    intro x h
    obtain ⟨s,m⟩ := models x h
    exact ⟨s.converted,m⟩
  unfold frameConstant
  rw [mul_assoc]
  exact B.transfer ((p.box d).estimate hC hX hY hL) hK hD

end ShellTests

end Ricci5.EguchiHanson.Link
