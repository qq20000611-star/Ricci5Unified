import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Banach

/-! # The projected equation as a compact perturbation of the ordinary Dirichlet problem

X is the space of sections with zero initial and lateral traces, Y the
compatible Dirichlet data, Z the multiplier functions on the axial circle.
No bound on the inverse of P uniform in the truncation is required. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Problem (X Y Z : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  P : X ≃L[ℝ] Y
  M : Z →L[ℝ] Y
  C : Y →L[ℝ] Z
  N : X →L[ℝ] Z
  G : Z ≃L[ℝ] Z
  gram : ∀ v, C (M v) = G v

namespace Problem
variable (a : Problem X Y Z)

/-- Vanishing of the heat operator on the moments. Equivalence with
the vanishing of the moments themselves is proved using periodicity. -/
def Projected (w : X) := a.C (a.P w) + a.N w = 0
def Solution (f : Y) (w : X) (v : Z) := a.P w = f + a.M v ∧ a.Projected w

def response (f : Y) (w : X) := -a.G.symm (a.C f + a.N w)

theorem multiplier {f : Y} {w : X} {v : Z} (e : a.P w = f + a.M v) :
    a.Projected w ↔ v = a.response f w := by
  unfold Projected response
  rw [e,map_add,a.gram,← a.G.injective.eq_iff (a := v),map_neg,a.G.apply_symm_apply]
  constructor <;> intro h <;> linear_combination (norm := module) h

def feedback : X →L[ℝ] X :=
  -(a.P.symm.toContinuousLinearMap.comp (a.M.comp (a.G.symm.toContinuousLinearMap.comp a.N)))

def rhs : Y →L[ℝ] X :=
  a.P.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.id ℝ _ - a.M.comp (a.G.symm.toContinuousLinearMap.comp a.C))

theorem reduced (f : Y) (w : X) :
    (1 - a.feedback) w = a.rhs f ↔ a.Solution f w (a.response f w) := by
  have step : (1 - a.feedback) w = a.rhs f ↔ a.P w = f + a.M (a.response f w) := by
    change w - -a.P.symm (a.M (a.G.symm (a.N w))) =
      a.P.symm (f - a.M (a.G.symm (a.C f))) ↔ _
    rw [← a.P.injective.eq_iff,map_sub,map_neg,a.P.apply_symm_apply,a.P.apply_symm_apply,
      response,map_neg,map_add,map_add]
    constructor <;> intro h <;> linear_combination (norm := module) h
  rw [step,Solution]
  exact ⟨fun e => ⟨e,(a.multiplier e).2 rfl⟩, And.left⟩

theorem compact (h : IsCompactOperator a.N) : IsCompactOperator a.feedback :=
  (((h.clm_comp a.G.symm.toContinuousLinearMap).clm_comp a.M).clm_comp
    a.P.symm.toContinuousLinearMap).neg

variable [CompleteSpace X]
theorem invertible (h : IsCompactOperator a.N)
    (inj : ∀ w v, a.Solution 0 w v → w = 0) : Function.Bijective ((1 - a.feedback : X →L[ℝ] X) : X → X) := by
  rcases (a.compact h).hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℝ) ≠ 0) with r|r
  · obtain ⟨w,e⟩ := r.exists_hasEigenvector
    have eq : a.feedback w = w := e.apply_eq_smul.trans (one_smul _ _)
    have sol := (a.reduced 0 w).mp (by simp [eq])
    exact (e.2 (inj _ _ sol)).elim
  · rw [spectrum.mem_resolventSet_iff,Algebra.algebraMap_eq_smul_one,one_smul,
      ContinuousLinearMap.isUnit_iff_bijective] at r
    exact r

theorem solve (h : IsCompactOperator a.N)
    (inj : ∀ w v, a.Solution 0 w v → w = 0) :
    ∃ (W : Y →L[ℝ] X) (R : Y →L[ℝ] Z), ∀ f,
      a.Solution f (W f) (R f) ∧
      ∀ w v, a.Solution f w v → w = W f ∧ v = R f := by
  let E := ContinuousLinearEquiv.ofBijective (1 - a.feedback : X →L[ℝ] X)
    (LinearMap.ker_eq_bot.mpr (a.invertible h inj).1)
    (LinearMap.range_eq_top.mpr (a.invertible h inj).2)
  let W := E.symm.toContinuousLinearMap.comp a.rhs
  let R := -(a.G.symm.toContinuousLinearMap.comp (a.C + a.N.comp W))
  have eq (f) : (1 - a.feedback) (W f) = a.rhs f := E.apply_symm_apply _
  refine ⟨W,R,fun f => ⟨(a.reduced _ _).mp (eq f),fun w v b => ?_⟩⟩
  have ev := (a.multiplier b.1).1 b.2
  subst v
  have ew := (a.invertible h inj).1 (((a.reduced f w).2 b).trans (eq f).symm)
  exact ⟨ew,by subst w; rfl⟩

end Problem
end Ricci5.Kummer.MovingCap
