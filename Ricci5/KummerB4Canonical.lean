import Ricci5.KummerB4Crossing

/-! # The actual error fields with exact supports, identities and estimates -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I J K M : Type*} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {a : Frame X ι} {z : J → Zone}

namespace Mesh
variable {g : Mesh I J} {D : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : Transfer z K E (Form (Space X))} {R P : J → Form (Space X)} {S : K → E}
    {L : J → Form (Space X)}
variable [FiniteDimensional ℝ E] {α β : ℝ} {l : Mesh M K}

structure Canonical (g : Mesh I J) (l : Mesh M K)
    (T : Transfer z K E (Form (Space X))) (R : J → Form (Space X)) (S : K → E)
    (P : J → Form (Space X)) (D α β : ℝ) : Prop where
  split : ∀ i, R i = T.lift S i + (z i).χ • P i + (z i).χ • T.interiorError R S P i +
    T.lift (T.exteriorError R S P) i
  innerSupport : Supported (fun i => (z i).Inner) (T.interiorError R S P)
  innerEstimate : g.Bound (inner D) (T.interiorError R S P)
  outerSupport : Supported T.active (T.exteriorError R S P)
  outerEstimate : l.Bound (outer D α β) (T.exteriorError R S P)
  mode : ∀ (M : J → Form (Space X)), Supported (fun i => (z i).Core) M →
    ∀ i, (z i).χ • (P i + M i) = (z i).χ • P i + M i

theorem Input.canonical (e : Input g l a T R S P D α β) :
    Canonical g l T R S P D α β := by
  obtain ⟨_,hα,_,hβ⟩ := e.exponent
  exact ⟨T.exact_split R S P e.marks.matching, T.inner_support R S P,
    e.inner.bound e.resolved (fun h t => InnerPatch.bound h t),
    T.exterior_active R S P e.marks.matching,
    e.outer.bound e.regular (fun h t => ImagePatch.bound h hα.le hβ.le e.marks t),
    fun _ h => Transfer.multiplier P h⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] in
theorem Canonical.strict (c : Canonical g l T R S P D α β) {y : K}
    (e : T.exteriorError R S P y ≠ 0) :
    ∃ i, T.Φ i = y ∧ (z i).A^(46/100:ℝ) < (z i).r ∧ (z i).r < (z i).A^(43/100:ℝ) := by
  obtain ⟨i,h,eq⟩ := not_not.mp (mt (c.outerSupport y) e)
  exact ⟨i,eq,Zone.strict h⟩
end Mesh

end Ricci5.Kummer.Residual
