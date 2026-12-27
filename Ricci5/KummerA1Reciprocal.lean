import Ricci5.KummerA1Avoid

/-! # Inversion and division in the coordinate algebra -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


theorem Smooth.inv (f : Smooth D F) (h : Away D F) : Smooth D (F⁻¹) :=
  fun _ j => (f _ j).inv (h.ne j)

theorem Smooth.pinv (f : Smooth D F) (h : Away D F) (i : Dir) :
    EqOn (pd i (F⁻¹)) (-(pd i F)*(F⁻¹*F⁻¹)) D := by
  intro z j
  apply (f.inv h).read i j
  have l := (f.along i j).inv (show F (line z (dir i) 0) ≠ 0 by rw [line_zero]; exact h.ne j)
  simp only [line_zero,div_eq_mul_inv,sq,mul_inv] at l
  exact l

theorem Positive.inv (h : Positive D F) (v : B D F) : Positive D (F⁻¹) := by
  obtain ⟨M,m,p⟩ := v
  exact ⟨M⁻¹,by positivity,fun z j =>
    (inv_le_inv₀ m (h.pos j)).mpr ((le_abs_self _).trans (p _ j))⟩

variable [OpenD D]
theorem Reg.inv (f : Reg D a k F) (h : Away D F) : Reg D a k (F⁻¹) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    apply reg_of_order (f.smooth.inv h) ⟨h.b,h.dom.h f.h⟩ (fun p => h.dom.tick (f.tick p))
    intro i n j
    have l := ih n (by have := cost_one i; omega) (f.lower (n:=n) (by omega))
    exact ((f.partial i j).neg.mul (l.mul l)).congr (f.smooth.pinv h i).symm

theorem Reg.div (f : Reg D a k F) (g : Reg D a k G) (h : Away D G) : Reg D a k (F/G) := by
  rw [div_eq_mul_inv]; exact f.mul (g.inv h)

end Ricci5.Kummer.AxisChart
