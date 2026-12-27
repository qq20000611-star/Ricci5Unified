import Ricci5.EguchiHansonSumMoments

/-! Compatibility of a scaled material PDE with its shell descriptions.
The tests and insertions may be represented in different material frames.
On the insertion support only the contracted entry is compared. -/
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

variable {C X Y L : ℝ} {e : DyadicError} {n : ℕ}
  {lam : P → Ricci5.PeriodMoments.Coeff}

structure Shells (h1 : (0:ℝ)<1) (S : Set P) (α C L X Y : ℝ) (e : DyadicError)
    (n : ℕ) where
  gram : AxialGram h1 S α L
  slow : e.slow n≤1
  source : ∀ j, Weighted (e.positive n) S α j C 1 (Y*ratio e.σ^j)
  motion : ∀ j, Weighted (e.positive n) S α j C ((e.slow n)^2) (X*ratio e.σ^j)
  cross : ∀ j, Weighted (e.positive n) S α j C (2*e.slow n) (X*ratio e.σ^j)
  adjoint : ∀ j, Adjoint S α C X e n j
  last : ℕ
  inner : Edge S α C X e n last
  outer : Edge S α C X e n (last+1)

namespace Shells
variable (p : Shells h1 S α C L X Y e n) {x : P}

structure Models (x : P) {v : Ricci5.PeriodMoments.Coeff}
    (s : Slice E (chartVol (e.positive n)) v) : Prop where
  matrix : ∀ i j, ∀ᵐ y ∂chartVol (e.positive n),
    ⟪s.tests i y,s.insert j y⟫=((e.a n)^4)⁻¹*(p.gram.localData x).entry i j y
  source : ∀ j, (p.source j).Represents x s.tests s.f
  motion : ∀ j, (p.motion j).Represents x s.motion s.w.value
  cross : ∀ j, (p.cross j).Represents x s.mixed (s.w.dz 0)
  adjoint : ∀ j, (p.adjoint j).Represents x s.defect s.w.value
  inner : p.inner.Represents x s.comm s.w.value
  outer : p.outer.Represents x s.comm s.w.value
  support : ∀ i, ∀ᵐ y ∂chartVol (e.positive n),
    y∉ringSet (e.a n) p.last ∪ ringSet (e.a n) (p.last+1) → s.comm i y=0

variable {p} {v : Ricci5.PeriodMoments.Coeff} {s : Slice E (chartVol (e.positive n)) v}

theorem Models.gram_eq (m : p.Models x s) (hx : x∈S) : s.gram=p.gram.A x := by
  rw [p.gram.matrix hx]
  funext i j
  rw [Slice.gram,pairingMatrix,Matrix.of_apply,L2.inner_def,Data.gram,Matrix.of_apply]
  rw [integral_congr_ae (m.matrix i j),integral_const_mul,normalized_integral (e.positive n) h1]

theorem Models.equation (m : p.Models x s) (hx : x∈S) :
    (p.gram.A x).mulVec v=
    -((∑' j, (p.source j).projection x)+
       (∑' j, ((p.motion j).projection x+(p.cross j).projection x))+
       (∑' j, (p.adjoint j).projection x)+(p.inner.projection x+p.outer.projection x)) := by
  have f := Interaction.sum (p:=p.source) m.source
  have d := Interaction.sum (p:=p.motion) m.motion
  have b := Interaction.sum (p:=p.cross) m.cross
  have g := Interaction.sum (p:=p.adjoint) m.adjoint
  have k := Interaction.two m.inner m.outer m.support
  rw [← m.gram_eq hx,f.tsum_eq,(d.add b).tsum_eq,g.tsum_eq,k]
  exact funext s.row

def box (p : Shells h1 S α C L X Y e n)
    (models : ∀ x∈S, ∃ s : Slice E (chartVol (e.positive n)) (lam x), p.Models x s) :
    PhysicalBox h1 S α C L X Y e n lam where
  gram := p.gram
  slow := p.slow
  source := p.source
  motion := p.motion
  cross := p.cross
  adjoint := p.adjoint
  last := p.last
  inner := p.inner
  outer := p.outer
  equation x hx := by
    obtain ⟨s,m⟩ := models x hx
    exact m.equation hx

end Shells

end ShellTests

end Ricci5.EguchiHanson.Link
