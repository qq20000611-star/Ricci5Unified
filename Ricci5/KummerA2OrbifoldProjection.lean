import Ricci5.KummerA2ProductTorus

/-! # Fibres of the map to the circle times the Kummer orbifold -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

namespace ProductLattice
open PeriodMap
variable (L : Submodule ℤ Fiber) [DiscreteTopology L] [IsZLattice ℝ L] {c : ℝ} (p : 0 < c)

def proj (c : ℝ) (x : E) : AddCircle c × FlatQuotient :=
  ((flat L c x).1,orbifoldMap L (transverse L x))

theorem onto : Function.Surjective (proj L c) := by
  rintro ⟨s,x⟩
  obtain ⟨u,rfl⟩ := (orbifoldMap_quotient L).surjective x
  obtain ⟨v,h⟩ := flat_onto L (s,u)
  have q := congrArg (fun w : AddCircle c × QuotientTorus L =>
      (w.1,orbifoldMap L w.2)) h
  exact ⟨v,q⟩

theorem proj_eq (x y : E) :
    proj L c x = proj L c y ↔ x-y ∈ periods L c ∨ x-reflect y ∈ periods L c := by
  have e : (flat L c (reflect y)).1 = (flat L c y).1 := by
    change (↑(reflect y 0) : AddCircle c) = ↑(y 0)
    simp [reflectSign]
  rw [←flat_eq,←flat_eq,proj,proj,Prod.mk.injEq,orbifoldMap_eq,
    Prod.ext_iff,Prod.ext_iff,e,←and_or_left]
  change _ ↔ _ ∧ (transverse L x = transverse L y ∨
    transverse L x = transverse L (reflect y))
  rw [transverse_reflected]

theorem factors {x y : E} (h : (simultaneous L p).moves x y) :
    proj L c x = proj L c y := by
  rw [proj_eq]
  rcases h with ⟨v,hv,rfl⟩|rfl
  · left
    rw [sub_add_cancel_left]
    exact (periods L c).neg_mem hv
  right
  simp

def quotient : (simultaneous L p).orbifold → AddCircle c × FlatQuotient :=
  Quot.lift (proj L c) (fun _ _ h => factors L p h)

theorem proj_mk (x : E) :
    quotient L p ((simultaneous L p).project x) = proj L c x := rfl

end ProductLattice

end Ricci5.Kummer.AxisHeat
