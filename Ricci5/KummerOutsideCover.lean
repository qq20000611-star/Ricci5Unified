import Ricci5.KummerWeightedPhysical
import Ricci5.KummerProductAtlasEquivariance
import Ricci5.KummerFlatUnits

/-! # Physical half-periods on the five-dimensional abelian cover -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p q : Torus} {b : Tip}

def foot (x : E) := wrap (tail x)

omit [FlatShape] in
theorem flat_tail (w : C2) (t : ℝ) : tail (flat (w,t)) = Hopf.pair w.1 w.2 := by
  ext i
  fin_cases i <;> rfl

theorem foot_flat (w : C2) (t : ℝ) : foot (flat (w,t)) = Kummer.periods w := by
  rw [foot,flat_tail]; rfl

theorem foot_neg (x : E) : foot (-x) = - foot x := by rw [foot,foot,map_neg,wrap_neg]

theorem foot_add (x y : E) : foot (x+y) = foot x + foot y := by
  obtain ⟨⟨i,r⟩,rfl⟩ := flat.surjective x
  obtain ⟨⟨j,s⟩,rfl⟩ := flat.surjective y
  rw [←map_add,Prod.mk_add_mk,foot_flat,foot_flat,foot_flat,map_add]

theorem foot_sub (x y : E) : foot (x-y) = foot x - foot y := by
  rw [sub_eq_add_neg,foot_add,foot_neg,sub_eq_add_neg]

theorem foot_reflect (x : E) : foot (reflect x) = - foot x := by
  rw [foot,ProductLattice.tail_reflect,wrap_neg,foot]

omit [FlatShape] in
theorem regular (p : Torus) : quotientPoint p ∈ Kummer.regular ↔ -p ≠ p := by
  constructor
  · intro h e
    obtain ⟨b,k,_⟩ := (fixed_iff_halfPeriod p).mp e
    exact h ⟨b,congrArg quotientPoint k⟩
  rintro h ⟨b,e⟩
  rcases (Quotient.exact e : signSetoid.r (halfPeriod b) p) with k|k
  · exact h (by rw [← k,neg_halfPeriod])
  · exact h (by rw [← k, ← neg_neg p, ← k, neg_halfPeriod])

theorem period (x : E) :
    x ∈ Outer.periods Outer.angles ↔ (∃ k : ℤ, x 0 = k*(2*Real.pi)) ∧ -foot x = foot x := by
  rw [←Outer.cell_periods Outer.aligned,show Outer.cell _ = Outer.physical from rfl]
  change x ∈ Outer.physical.Λ ↔ _
  rw [Outer.physical_mem,neg_eq_iff_add_eq_zero,←foot_add,foot,map_add]
  apply and_congr_right
  intro _
  rw [show wrap (tail x + tail x) = PeriodMap.projection toBasis (tail x + tail x) from rfl,
    PeriodMap.deck,map_add]
  simp only [funext_iff,Pi.add_apply]
  simp_rw [←two_mul]
  exact Classical.skolem

end Ricci5.Outside
