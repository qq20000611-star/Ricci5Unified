import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-! The Fredholm step in B2, with the convention Δ = trace ∇².
Here J is the inclusion from the form domain, and R is the
variational solution operator of (1 - Δ)u = f. -/
noncomputable section
open scoped InnerProductSpace
namespace Ricci5.RoughFredholm

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem complement_inverse [CompleteSpace H] (T : H →L[ℝ] H)
    (hc : IsCompactOperator T) (h : ∀ x : H, T x = x → x = 0) :
    ∃ B : H →L[ℝ] H, ∀ x, B x - T (B x) = x := by
  have un : IsUnit (1 - T) := by
    rcases hc.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℝ) ≠ 0) with e|r
    · obtain ⟨x,hx,ne⟩ := e.exists_hasEigenvector
      have fix := Module.End.mem_eigenspace_iff.mp hx
      rw [one_smul] at fix
      exact (ne (h x fix)).elim
    · simpa only [spectrum.mem_resolventSet_iff,map_one] using r
  refine ⟨↑un.unit⁻¹,fun x => ?_⟩
  have e := congrArg (fun A : H →L[ℝ] H => A x) un.unit.mul_inv
  exact e

/-- The H¹ form contains the mass term. Subtracting it leaves the
Dirichlet form, whose negative is the weak rough Laplacian. -/
def Weak (J : V →L[ℝ] H) (u : V) (f : H) : Prop :=
  ∀ v : V, ⟪u, v⟫_ℝ - ⟪J v, J u⟫_ℝ = -⟪J v, f⟫_ℝ

variable (J : V →L[ℝ] H) (R : H →L[ℝ] V)
  (pair : ∀ (x : H) (v : V), ⟪R x, v⟫_ℝ = ⟪J v, x⟫_ℝ)

include pair in
theorem weak_iff {u : V} {f : H} : Weak J u f ↔ u = R (J u - f) := by
  constructor
  · intro w
    apply ext_inner_right ℝ
    intro v
    rw [pair,inner_sub_right]
    linarith [w v]
  · intro e v
    conv_lhs => lhs; rw [e,pair,inner_sub_right]
    linarith

include pair in
theorem solve [CompleteSpace H] (compact : IsCompactOperator (J.comp R))
    (ker : ∀ x : H, J (R x) = x → x = 0) :
    ∃ G : H →L[ℝ] V, ∀ f u, Weak J u f ↔ u = G f := by
  obtain ⟨B,inv⟩ := complement_inverse (J.comp R) compact ker
  refine ⟨-(R.comp B),?_⟩
  intro f u
  have e : B f - J (R (B f)) = f := inv f
  have sol : Weak J (-(R (B f))) f := by
    rw [weak_iff J R pair,map_neg,show -J (R (B f)) - f = -(B f) by
      rw [sub_eq_add_neg, ← neg_add, add_comm, ← sub_eq_iff_eq_add.mp e], map_neg]
  change Weak J u f ↔ u = -(R (B f))
  refine ⟨fun w => ?_,fun hu => hu.symm ▸ sol⟩
  have d : Weak J (u - -(R (B f))) 0 := by
    intro v
    rw [map_sub,inner_sub_left,inner_sub_right,inner_zero_right]
    linarith [w v,sol v]
  have fix := (weak_iff J R pair).mp d
  rw [sub_zero] at fix
  have z := ker _ (congrArg J fix.symm)
  exact sub_eq_zero.mp (fix.trans (by rw [z,map_zero]))

end Ricci5.RoughFredholm
