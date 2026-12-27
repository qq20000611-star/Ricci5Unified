import Ricci5.KummerFlatAxes

/-! Identifying the actual torus quotient and its regular orbifold coordinates. -/
noncomputable section
open Function Set
open scoped Quaternion InnerProductSpace
namespace Ricci5.Kummer
open Forms CanonicalForm PeriodFrame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace FlatHyperKahler
open Forms.IndependentMarking Hopf MeasureTheory
variable (H : FlatHyperKahler V)

variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

def wrapV : V →+ Torus :=
  (H.periodMap L).groupProjection.comp H.axes.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom

theorem wrapV_kernel (x : V) : H.wrapV L x = 0 ↔ x ∈ L := by
  change (H.periodMap L).projection (H.axes.symm x) = 0 ↔ _
  rw [periodMap,PeriodMap.ker_ofLattice,mem_lattice,H.axes.apply_symm_apply]

theorem wrapV_quotient : Topology.IsQuotientMap (H.wrapV L) :=
  ((H.periodMap L).open_projection.isQuotientMap (H.periodMap L).continuous_projection
    (H.periodMap L).projection_surjective).comp H.axes.symm.toHomeomorph.isQuotientMap

def descent : (V ⧸ L.toAddSubgroup) →+ Torus :=
  QuotientAddGroup.lift L.toAddSubgroup (H.wrapV L)
    (fun x hx => (H.wrapV_kernel L x).mpr hx)

theorem descent_bijective : Bijective (H.descent L) := by
  constructor
  · intro x y h
    apply sub_eq_zero.mp
    have e : H.descent L (x-y) = 0 := by rw [map_sub,h,sub_self]
    generalize x-y = z at e ⊢
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective z
    exact (QuotientAddGroup.eq_zero_iff v).mpr ((H.wrapV_kernel L v).mp e)
  · intro t
    obtain ⟨x,hx⟩ := (H.wrapV_quotient L).surjective t
    exact ⟨QuotientAddGroup.mk x,hx⟩

def identify : (V ⧸ L.toAddSubgroup) ≃ₜ+ Torus := by
  let e := AddEquiv.ofBijective (H.descent L) (H.descent_bijective L)
  refine ⟨e,?_,?_⟩
  · exact (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.mpr
      (H.wrapV_quotient L).continuous
  · apply (H.wrapV_quotient L).continuous_iff.mpr
    have eq : e.symm ∘ H.wrapV L = (QuotientAddGroup.mk : V → V ⧸ L.toAddSubgroup) :=
      funext fun x => e.symm_apply_apply (QuotientAddGroup.mk x)
    exact eq.symm ▸ (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous

theorem identify_mk (x : V) : H.identify L (QuotientAddGroup.mk x) = H.wrapV L x := rfl

theorem periods_coords (x : V) :
    @periods (H.periodMap L).shape (H.coords (H.periodMap L).lengthUnit x) = H.wrapV L x := by
  let A := H.periodMap L
  change @wrap A.shape (windowLinear.symm (A.lengthUnit⁻¹ • windowLinear (H.axes.symm x))) = _
  rw [map_smul,windowLinear.symm_apply_apply,A.project_in_units]
  rfl

def orbifold (x : V) := quotientPoint (H.wrapV L x)

theorem orbifold_quotient : Topology.IsQuotientMap (H.orbifold L) :=
  (show Topology.IsQuotientMap quotientPoint from isQuotientMap_quotient_mk').comp
    (H.wrapV_quotient L)

theorem orbifold_eq (x y : V) : H.orbifold L x = H.orbifold L y ↔ x-y ∈ L ∨ x+y ∈ L := by
  rw [←H.wrapV_kernel,←H.wrapV_kernel,map_sub,map_add,sub_eq_zero,add_eq_zero_iff_eq_neg]
  exact ⟨fun h => Quotient.exact h,fun h => Quotient.sound (s:=signSetoid) h⟩

end FlatHyperKahler
end Ricci5.Kummer
