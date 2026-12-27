import Ricci5.KummerA2MarkedOrbifold

/-! # The character of each lifted derivative, including the odd bundle -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

namespace ProductLattice
open PeriodMap
variable (L : Submodule ℤ Fiber) [DiscreteTopology L] [IsZLattice ℝ L] {c : ℝ} (p : 0 < c)

def flip (c : ℝ) (x : AddCircle c × QuotientTorus L) := (x.1,-x.2)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem flat_flip (x : E) : flat L c (reflect x) = flip L c (flat L c x) := by
  apply Prod.ext
  · change (↑(reflect x 0) : AddCircle c) = ↑(x 0)
    simp [reflectSign]
  exact transverse_reflected L x

/-- A section of character s in the constant frame on the two-fold cover. -/
def Character (c s : ℝ) (F : Field) :=
  ∃ f : ℝ → AddCircle c × QuotientTorus L → ℝ,
    (∀ t x, F (t,x) = f t (flat L c x)) ∧
    (∀ t x, f t (flip L c x) = s * f t x) ∧
    (s ≠ 1 → ∀ t u b, f t (u,fixedTip L b) = 0)

theorem fixed_flip (u : AddCircle c) (b : Tip) :
    flip L c (u,fixedTip L b) = (u,fixedTip L b) := by
  have j := (fixedTip_iff L (fixedTip L b)).mpr
    ⟨b,rfl,fun i e => halfPeriod_injective (by
      simpa [fixedTip] using congrArg (identify L) e)⟩
  exact Prod.ext rfl j

theorem of_periodic {F : Field} {s : ℝ}
    (h : ∀ v ∈ periods L c, Transforms (translate v) 1 F)
    (g : Transforms inversion s F) : Character L c s F := by
  choose r e using (flat_onto (c:=c) L)
  let f (t : ℝ) y := F (t,r y)
  have pull (t : ℝ) (x : E) : F (t,x) = f t (flat L c x) := by
    let y := r (flat L c x)
    have j : x - y ∈ periods L c := (flat_eq L _ _).mp (e _).symm
    have u := h _ j (t,y)
    simpa [show y + (x-y) = x by abel,f,y] using u
  have parity (t x) : f t (flip L c x) = s * f t x := by
    obtain ⟨y,rfl⟩ := flat_onto L x
    rw [← flat_flip,←pull,←pull]
    simpa only [invert_apply] using g (t,y)
  refine ⟨f,pull,parity,?_⟩
  intro n t u b
  have j := parity t (u,fixedTip L b)
  rw [fixed_flip] at j
  exact (mul_eq_zero.mp (show (s-1)*f t (u,fixedTip L b) = 0 by
    rw [sub_mul,one_mul,←j,sub_self])).resolve_left (sub_ne_zero.mpr n)

def Descended (c : ℝ) (s : Parity) (V : Tower) :=
  (∀ w, Character L c (s.val * inversion.char w) (V w)) ∧
    Character L c s.val (P V) ∧
    (s = .even → ∃ f g : ℝ → AddCircle c × FlatQuotient → ℝ, ∀ z : Y,
       V [] z = f z.1 (proj L c z.2) ∧ P V z = g z.1 (proj L c z.2))

theorem descends {s : Parity} {V : Tower} (h : Component (simultaneous L p) s V) :
    Descended L c s V := by
  refine ⟨fun w => of_periodic L (fun v j => ?_) (h.parity w),
    of_periodic L (fun v j => (h.period v j).operator) h.parity.operator,fun j => ?_⟩
  · simpa only [translate_char,one_mul] using h.period v j w
  subst s
  exact even L p h

end ProductLattice

end Ricci5.Kummer.AxisHeat
