import Ricci5.KummerLatticeQuotient
import Ricci5.KummerPathK3

/-! Marked Kummer resolution of a quotient by any full lattice. -/
noncomputable section
open Function Set MeasureTheory
namespace Ricci5.Kummer.PeriodMap
open Hopf

variable (L : Submodule ℤ Source) [DiscreteTopology L] [IsZLattice ℝ L]

def orbifoldMap (x : QuotientTorus L) : FlatQuotient :=
  quotientPoint (identify L x)

theorem orbifoldMap_eq (x y : QuotientTorus L) :
    orbifoldMap L x = orbifoldMap L y ↔ x = y ∨ x = -y := by
  change quotientPoint (identify L x) = quotientPoint (identify L y) ↔ _
  constructor
  · intro h
    rcases (Quotient.exact h : signSetoid.r (identify L x) (identify L y)) with e|e
    · exact Or.inl ((identify L).injective e)
    · exact Or.inr ((identify L).injective (e.trans (identify_neg L y).symm))
  · rintro (rfl|rfl)
    · rfl
    · exact Quotient.sound (Or.inr (identify_neg L y) : signSetoid.r _ _)

theorem orbifoldMap_quotient : Topology.IsQuotientMap (orbifoldMap L) := by
  have q : Topology.IsQuotientMap quotientPoint := isQuotientMap_quotient_mk'
  exact q.comp (identify L).toHomeomorph.isQuotientMap

def fixedTip (b : Tip) : QuotientTorus L := (identify L).symm (halfPeriod b)

theorem fixedTip_iff (x : QuotientTorus L) : -x = x ↔ ∃! b, fixedTip L b = x := by
  rw [← (identify L).injective.eq_iff,identify_neg,fixed_iff_halfPeriod]
  simp only [fixedTip,ContinuousAddEquiv.symm_apply_eq]

theorem orbifoldMap_fixedTip (b : Tip) : orbifoldMap L (fixedTip L b) = tipPoint b := by
  unfold orbifoldMap fixedTip
  rw [ContinuousAddEquiv.apply_symm_apply]
  rfl

/-- The normalized K3 has exactly this lattice quotient as its base. -/
structure MarkedResolution : Prop where
  scale : (ofLattice L).lengthUnit ^ 4 = ZLattice.covolume L
  periods : ∀ x, (ofLattice L).projection x = 0 ↔ x ∈ L
  projection : ∀ x, identify L (QuotientAddGroup.mk x) =
    @wrap (ofLattice L).shape ((ofLattice L).lengthUnit⁻¹ • x)
  involution : ∀ x, identify L (-x) = -identify L x
  quotient : Topology.IsQuotientMap (orbifoldMap L)
  orbits : ∀ x y, orbifoldMap L x = orbifoldMap L y ↔ x = y ∨ x = -y
  fixed : ∀ x, -x = x ↔ ∃! b, fixedTip L b = x
  exceptional : ∀ b v, @blowdown (ofLattice L).shape (@bolt (ofLattice L).shape b v) =
    orbifoldMap L (fixedTip L b)
  k3 : @KummerK3 (ofLattice L).shape

theorem marked_resolution : MarkedResolution L where
  scale := volume_ofLattice L
  periods := ker_ofLattice L
  projection := identify_mk L
  involution := identify_neg L
  quotient := orbifoldMap_quotient L
  orbits := orbifoldMap_eq L
  fixed := fixedTip_iff L
  exceptional b _ := (orbifoldMap_fixedTip L b).symm
  k3 := @kummer_k3 (ofLattice L).shape

end Ricci5.Kummer.PeriodMap
