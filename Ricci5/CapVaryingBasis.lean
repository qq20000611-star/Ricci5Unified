import Ricci5.CapMaterialConstraint
import Ricci5.CapTestBasis

/-! Exact change of basis at the level of the constrained material
equation, allowing independent variation on each observation patch.
Only the untransformed tests have to be differentiated. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Matrix.Norms.Operator
namespace Ricci5.PeriodMoments
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Material
variable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}
    {I J : Interval}

theorem zero_integrals {U : PeriodMatrix} (hu : U.det≠0)
    (q : Fin 3 → Lp E 2 μ) (w : Lp E 2 μ) :
    (∀ i, (∫ y, ⟪recombine U q i y,w y⟫ ∂μ)=0) ↔ ∀ i, (∫ y, ⟪q i y,w y⟫ ∂μ)=0 := by
  have eq (m : Fin 3 → Lp E 2 μ) : (∀ i, (∫ y, ⟪m i y,w y⟫ ∂μ)=0) ↔ testMap m w=0 := by
    simp only [←testMap_integral]
    exact ⟨fun h => funext h,fun h i => congrFun h i⟩
  rw [eq,eq,test_basis_zero hu]

structure Constraint (q : Fin 3 → Patch E μ I J) (w : Patch E μ I J) where
  A : ℝ → PeriodMatrix
  B : ℝ → PeriodMatrix
  meet : A 0=B 0
  timeRank : ∀ r∈I.carrier, (A r).det≠0
  axisRank : ∀ r∈J.carrier, (B r).det≠0
  time : ∀ r∈I.carrier, ∀ i, (∫ y,
    ⟪recombine (A r) (fun j => (q j).time r) i y,w.time r y⟫ ∂μ)=0
  axis : ∀ r∈J.carrier, ∀ i, (∫ y,
    ⟪recombine (B r) (fun j => (q j).axis r) i y,w.axis r y⟫ ∂μ)=0

theorem Constraint.to_zero {q : Fin 3 → Patch E μ I J} {w : Patch E μ I J}
    (p : Constraint q w) (i) : (q i).ZeroMoment w where
  time r hr := (zero_integrals (p.timeRank r hr) _ _).mp (p.time r hr) i
  axis r hr := (zero_integrals (p.axisRank r hr) _ _).mp (p.axis r hr) i

/-- Data before converting the coefficients of the inserted forcing.
The projected PDE itself is written in the given physical bases. -/
structure FramedSlice (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) (V : PeriodMatrix) (v : Coeff) where
  I : Interval
  J : Interval
  c : ℝ
  q : Fin 3 → Patch E μ I J
  w : Patch E μ I J
  insert : Fin 3 → Lp E 2 μ
  f : Lp E 2 μ
  transverse : Lp E 2 μ
  defect : Fin 3 → Lp E 2 μ
  comm : Fin 3 → Lp E 2 μ
  pde : w.heat c=transverse+f+synthesize (recombine V insert) v
  adjoint : ∀ i, ⟪(q i).value,transverse⟫=⟪defect i+comm i,w.value⟫
  moment : Constraint q w

def FramedSlice.converted {V : PeriodMatrix} {v : Coeff} (s : FramedSlice E μ V v) :
    Slice E μ (V.transpose.mulVec v) where
  I := s.I
  J := s.J
  c := s.c
  q := s.q
  w := s.w
  insert := s.insert
  f := s.f
  transverse := s.transverse
  defect := s.defect
  comm := s.comm
  pde := by rw [s.pde,insert_basis]
  adjoint := s.adjoint
  moment := s.moment.to_zero

end Material

end Ricci5.PeriodMoments
