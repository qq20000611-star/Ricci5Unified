import Ricci5.KummerA2ProductTips

/-! # The lift modulo periods is precisely the circle times the marked torus -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

namespace ProductLattice
open PeriodMap
variable (L : Submodule ℤ Fiber) [DiscreteTopology L] [IsZLattice ℝ L] {c : ℝ} (p : 0 < c)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
def flat (c : ℝ) : E →+ AddCircle c × QuotientTorus L where
  toFun x := (x 0,transverse L x)
  map_zero' := by simp [transverse]
  map_add' x y := by simp [transverse]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem flat_onto : Function.Surjective (flat L c) := by
  rintro ⟨s,x⟩
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨join t v,?_⟩
  change ((↑(join t v 0) : AddCircle c),transverse L (join t v)) = _
  rw [join_zero,transverse,tail_join]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem flat_eq_zero (x : E) : flat L c x = 0 ↔ x ∈ periods L c := by
  change ((↑(x 0) : AddCircle c),transverse L x) = (0,0) ↔
    (∃ k : ℤ, x 0 = k*c) ∧ tail x ∈ L
  rw [Prod.mk.injEq,transverse,AddCircle.coe_eq_zero_iff,QuotientAddGroup.eq_zero_iff]
  exact and_congr (exists_congr (fun k => by rw [zsmul_eq_mul,eq_comm])) Iff.rfl

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem flat_eq (x y : E) : flat L c x = flat L c y ↔ x-y ∈ periods L c := by
  rw [←sub_eq_zero,←map_sub,flat_eq_zero]

def torus : E ⧸ (simultaneous L p).Λ ≃+ AddCircle c × QuotientTorus L :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (show (simultaneous L p).Λ = (flat L c).ker from
      AddSubgroup.ext fun x => (flat_eq_zero L x).symm)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (flat_onto L))

theorem torus_mk (x : E) :
    torus L p (QuotientAddGroup.mk x) = flat L c x := rfl

end ProductLattice

end Ricci5.Kummer.AxisHeat
