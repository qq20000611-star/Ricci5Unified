import Ricci5.KummerFlatUnits
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
The concrete parametrization accepts every full discrete lattice in an
orthonormal hyper-Kähler frame. The torus identification is an additive
homeomorphism, hence also intertwines the sign involutions.
-/
noncomputable section
open Function Set MeasureTheory
namespace Ricci5.Kummer
open Hopf

namespace PeriodMap
variable (A : PeriodMap)

def groupProjection : Source →+ Torus where
  toFun := A.projection
  map_zero' := by rw [projection,map_zero];rfl
  map_add' x y := by rw [projection,map_add,basisWrap_add];rfl

@[fun_prop] theorem continuous_projection : Continuous A.projection :=
  continuous_basisWrap.comp A.continuous

theorem open_projection : IsOpenMap A.projection := by
  have h : IsOpenMap basisWrap := IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (.of_forall fun _ => QuotientAddGroup.mk_surjective)
  exact h.comp A.toHomeomorph.isOpenMap

variable (L : Submodule ℤ Source) [DiscreteTopology L] [IsZLattice ℝ L]

def ofLattice : PeriodMap :=
  ((IsZLattice.basis L).ofZLatticeBasis ℝ L).equivFun.toContinuousLinearEquiv

theorem volume_ofLattice : (ofLattice L).lengthUnit ^ 4 = ZLattice.covolume L := by
  rw [lengthUnit_four,ZLattice.covolume_eq_det_inv L (IsZLattice.basis L),LinearEquiv.coe_det]
  rfl

theorem ker_ofLattice (x : Source) : (ofLattice L).projection x = 0 ↔ x ∈ L := by
  have cast (n : ℤ) : algebraMap ℤ ℝ n = (n:ℝ) := by
    simpa only [Int.cast_id] using map_intCast (algebraMap ℤ ℝ) n
  let b := (IsZLattice.basis L).ofZLatticeBasis ℝ L
  have e : Submodule.span ℤ (Set.range b) = L :=
    (IsZLattice.basis L).ofZLatticeBasis_span ℝ L
  rw [deck]
  constructor
  · rintro ⟨n,h⟩
    apply e ▸ (show x ∈ Submodule.span ℤ (Set.range b) from ?_)
    apply (b.mem_span_iff_repr_mem ℤ x).mpr
    intro i
    exact ⟨n i, by rw [cast]; exact (congrFun h i).symm⟩
  · intro hx
    have k := (b.mem_span_iff_repr_mem ℤ x).mp (e.symm ▸ hx)
    choose n hn using k
    exact ⟨n,funext fun i => by
      have hi := hn i
      rw [cast] at hi
      exact hi.symm⟩

abbrev QuotientTorus := Source ⧸ L.toAddSubgroup

def descend : QuotientTorus L →+ Torus :=
  QuotientAddGroup.lift L.toAddSubgroup (ofLattice L).groupProjection
    (fun x hx => (ker_ofLattice L x).mpr hx)

theorem descend_mk (x : Source) :
    descend L (QuotientAddGroup.mk x) = (ofLattice L).projection x := rfl

theorem descend_bijective : Bijective (descend L) := by
  constructor
  · intro u v e
    apply sub_eq_zero.mp
    have zero : descend L (u-v) = 0 := by rw [map_sub,e,sub_self]
    generalize u-v = z at zero ⊢
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
    exact (QuotientAddGroup.eq_zero_iff x).mpr ((ker_ofLattice L x).mp zero)
  · intro t
    obtain ⟨x,hx⟩ := (ofLattice L).projection_surjective t
    exact ⟨QuotientAddGroup.mk x,hx⟩

def identify : QuotientTorus L ≃ₜ+ Torus := by
  let e := AddEquiv.ofBijective (descend L) (descend_bijective L)
  refine ⟨e,?_,?_⟩
  · exact (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.mpr
      (ofLattice L).continuous_projection
  · have q := (ofLattice L).open_projection.isQuotientMap
      (ofLattice L).continuous_projection (ofLattice L).projection_surjective
    apply q.continuous_iff.mpr
    have eq : e.symm ∘ (ofLattice L).projection =
        (QuotientAddGroup.mk : Source → QuotientTorus L) :=
      funext fun x => e.symm_apply_apply (QuotientAddGroup.mk x)
    exact eq.symm ▸ (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous

theorem identify_mk (x : Source) :
    identify L (QuotientAddGroup.mk x) =
      @wrap (ofLattice L).shape ((ofLattice L).lengthUnit⁻¹ • x) :=
  ((ofLattice L).project_in_units x).symm

theorem identify_neg (x : QuotientTorus L) : identify L (-x) = -identify L x := map_neg _ _

end PeriodMap
end Ricci5.Kummer
