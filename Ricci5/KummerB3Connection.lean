import Ricci5.KummerB3Background

/-! # Covariant derivative of the split connection difference -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor

variable {Ω : Type*} {p : ScaleDomain Ω} {m : Ω → Slice}

def ScaleMix (p : ScaleDomain Ω) (x) := p.M x+p.N x

namespace Background
variable (h : Background p m)
include h

theorem db (a : D) (i j : I) : Est p 1 p.M (fun x => (m x).db a i j) := by
  cases a using Fin.cases
  · simp only [Slice.db, Fin.cases_zero, Matrix.neg_apply,mul_apply]
    apply Est.neg
    apply Est.finite
    intro l
    apply Est.right _ (h.inverse l j)
    apply Est.finite
    intro k
    exact (h.inverse i k).left (h.speed k l)
  · simp only [Slice.db,Fin.cases_succ,Matrix.zero_apply]
    exact Est.zero p.M_nn

theorem dS (a : D) (i j : I) : Est p 2 (ScaleMix p) (fun x => (m x).dS a i j) := by
  cases a using Fin.cases with
  | zero => exact (h.axial i j).mono fun x => le_add_of_nonneg_left (p.M_nn _)
  | succ k => exact (h.space k i j).mono fun x => le_add_of_nonneg_right (p.N_nn _)

theorem dRaised (a : D) (i j : I) : Est p 2 (ScaleMix p)
    (fun x => (m x).dRaised a i j) := by
  simp only [Slice.dRaised,Matrix.mul_apply]
  apply Est.div_const
  apply Est.add
  · apply Est.finite
    intro l
    exact (h.db a j l).mul_le (h.speed l i) fun x =>
      (p.M_sq x).trans (le_add_of_nonneg_left (p.M_nn _))
  · apply Est.finite
    intro l
    exact (h.inverse j l).left (h.dS a l i)

theorem dLower (a : D) (i j : I) : Est p 2 (ScaleMix p)
    (fun x => (m x).dLower a i j) :=
  (h.c.left (h.dS a i j)).neg.div_const _

theorem covariant (a i j k : D) : Est p 2 (ScaleMix p) (fun x => (m x).dC a i j k) := by
  have nn (x) : 0 ≤ ScaleMix p x := add_nonneg (p.M_nn x) (p.N_nn x)
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp only [Slice.dC,Slice.coefficients,Fin.cases_zero,Fin.cases_succ] <;>
    first | exact Est.zero nn | exact h.dRaised _ _ _ | exact h.dLower _ _ _

end Background

theorem mixed_weight {f g : Ω → ℝ} (a : Est p 2 (ScaleMix p) f) (b : Est p 0 p.H g) :
    Est p 2 p.rem (fun x => f x*g x) := by
  apply a.mul_le b
  intro x
  unfold ScaleMix
  change _ ≤ (p.H x)^2+p.H x*p.M x + p.H x*p.N x
  linarith only [sq_nonneg (p.H x)]

theorem first_weight {n m : ℕ} {f g : Ω → ℝ} (a : Est p n p.M f) (b : Est p m p.H g) :
    Est p (n+m) p.rem (fun x => f x*g x) :=
  a.mul_le b fun x => (mul_comm _ _).le.trans (p.HM x)

theorem first_small {n m : ℕ} {f g : Ω → ℝ} (a : Est p n p.M f) (b : Est p m p.H g) :
    Est p (n+m) p.H (fun x => f x*g x) :=
  a.mul_le b fun x => mul_le_of_le_one_left (p.H_nn _) (p.M_one x)

end Ricci5.Kummer.Projection.Tensor
