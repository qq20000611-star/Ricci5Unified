import Ricci5.CapMaterialVariation

/-! The local multiplier equation derived from a material PDE. The
adjoint identity only pairs against the actual solution. It separates
the transverse defect from the commutator with the cutoff. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace Ricci5.PeriodMoments.Material
open Ricci5.Kummer.CapHeat
variable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

/-- Space and time are both centered and already scaled. The test is
the dual density for the fixed material measure, with the cutoff. -/
structure Slice (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure X) (v : Coeff) where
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
  pde : w.heat c=transverse+f+synthesize insert v
  adjoint : ∀ i, ⟪(q i).value,transverse⟫=⟪defect i+comm i,w.value⟫
  moment : ∀ i, (q i).ZeroMoment w

namespace Slice
variable {v : Coeff} (s : Slice E μ v)

abbrev tests (i : Fin 3) := (s.q i).value
abbrev motion (i : Fin 3) := (s.q i).heat s.c
abbrev mixed (i : Fin 3) := (-2*s.c) • (s.q i).dz 0
abbrev gram := pairingMatrix s.tests s.insert

theorem row (i : Fin 3) : (s.gram.mulVec v) i =
    -(⟪s.tests i,s.f⟫+(⟪s.motion i,s.w.value⟫+⟪s.mixed i,s.w.dz 0⟫)+
      ⟪s.defect i,s.w.value⟫+⟪s.comm i,s.w.value⟫) := by
  have h := (s.moment i).heat_identity (s.q i) s.w s.c
  rw [s.pde,inner_add_right,inner_add_right,s.adjoint,inner_add_left] at h
  have m := congrFun (test_synthesize s.tests s.insert v) i
  rw [testMap_apply] at m
  rw [← m]
  unfold tests motion mixed
  linarith only [h]

theorem multiplier (hd : s.gram.det≠0) :
    v=multipliers s.gram (testMap s.tests s.f+
      (testMap s.motion s.w.value + testMap s.mixed (s.w.dz 0)) +
      testMap s.defect s.w.value + testMap s.comm s.w.value) := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    (s.gram.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
  rw [multipliers_eq hd]
  exact funext s.row

end Slice

end Ricci5.PeriodMoments.Material
