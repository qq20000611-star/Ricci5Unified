import Ricci5.KummerOuterIndex
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Independence of the selected monomials on any positive box -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

def exps (p : Key n s) : Ix →₀ ℕ := Finsupp.equivFunOnFinite.symm p.val

@[simp] theorem exps_apply (p : Key n s) (i : Ix) : exps p i = p.val i := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply p.val) i

theorem exps_injective : Function.Injective (exps (s:=s) (n:=n)) := by
  intro p q h
  exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

theorem separate (d : Key n s → ℝ)
    (h : ∀ x : Ix → ℝ, (∀ i, 0 < x i) → ∑ p, d p * ∏ i, x i ^ p.val i = 0) : d = 0 := by
  classical
  let P : MvPolynomial Ix ℝ := ∑ p, MvPolynomial.monomial (exps p) (d p)
  have b : P = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.Ioi 0) (fun _ => Set.Ioi_infinite _)
    intro x k
    rw [map_zero]
    refine Eq.trans ?_ (h x fun i => k i (mem_univ _))
    rw [show P = ∑ p, MvPolynomial.monomial (exps p) (d p) from rfl,MvPolynomial.eval_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
    simp only [exps_apply]
  funext p
  have j := congrArg (fun Q : MvPolynomial Ix ℝ => Q.coeff (exps p)) b
  simpa [P,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,exps_injective.eq_iff] using j

end Ricci5.Outer
