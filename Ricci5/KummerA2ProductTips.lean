import Ricci5.KummerA2ProductCover
import Ricci5.KummerLatticeModel

/-! # The sixteen axes carry exactly the labels of the marked Kummer resolution -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

namespace ProductLattice
variable (L : Submodule ℤ Fiber) [DiscreteTopology L] [IsZLattice ℝ L] {c : ℝ} (p : 0 < c)

open PeriodMap
def transverse (x : E) : QuotientTorus L := QuotientAddGroup.mk (tail x)

omit [DiscreteTopology ↥L] [IsZLattice ℝ L] in
theorem transverse_reflected (x : E) : transverse L (reflect x) = -transverse L x := by
  rw [transverse,tail_reflect,QuotientAddGroup.mk_neg]
  rfl

omit [DiscreteTopology ↥L] [IsZLattice ℝ L] in
theorem double (x : E) : tail x + tail x ∈ L ↔ -transverse L x = transverse L x := by
  rw [transverse,←QuotientAddGroup.mk_neg,QuotientAddGroup.eq,neg_neg]
  rfl

theorem sixteen (x : E) : (simultaneous L p).radius.ρ x = 0 ↔
    ∃! b : Tip, fixedTip L b = transverse L x :=
  (zero L p x).trans ((double L x).trans (fixedTip_iff L _))

theorem every (b : Tip) : ∃ x : E, x 0 = 0 ∧ transverse L x = fixedTip L b ∧
    (simultaneous L p).radius.ρ x = 0 ∧
    orbifoldMap L (transverse L x) = tipPoint b := by
  obtain ⟨v,h⟩ := QuotientAddGroup.mk_surjective (fixedTip L b)
  have e : transverse L (join 0 v) = fixedTip L b := by rw [transverse,tail_join]; exact h
  refine ⟨join 0 v,join_zero _ _,e,?_,by rw [e,orbifoldMap_fixedTip]⟩
  rw [sixteen]
  refine ⟨b,e.symm,fun b' k => ?_⟩
  apply halfPeriod_injective
  have eq := congrArg (identify L) (k.trans e)
  simpa only [fixedTip,ContinuousAddEquiv.apply_symm_apply] using eq

theorem central_tip (x : E) :
    (central L p).radius.ρ x = 0 ↔ transverse L x = fixedTip L 0 := by
  have e : fixedTip L 0 = 0 := by rw [fixedTip,map_zero,map_zero]
  rw [central_zero,e,transverse,QuotientAddGroup.eq_zero_iff]
  rfl

end ProductLattice

end Ricci5.Kummer.AxisHeat
