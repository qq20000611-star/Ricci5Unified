import Ricci5.KummerA6Dense

/-! # Use a common time exponent strictly above one half -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Young
open Sewing
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b x y z γ β C D : ℝ} {f : ℝ → E} {g : ℝ → F}

omit [NormedSpace ℝ E] in
theorem Path.weaken (h : Path a b γ C f) (p : 0 < β) (q : β ≤ γ) :
    Path a b β (C*|b-a|^(γ-β)) f := by
  have v := h.nn
  refine ⟨p,by positivity,?_⟩
  intro x i y j
  have m : |y-x| ≤ |b-a| := by
    apply le_trans (b:=b-a) _ (le_abs_self _)
    rw [abs_le]
    constructor <;> linarith [i.1,i.2,j.1,j.2]
  apply (h.inc _ i _ j).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ v
  have d := Real.rpow_le_rpow (abs_nonneg _) m (sub_nonneg.mpr q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right d (Real.rpow_nonneg (abs_nonneg (y-x)) β))
  rw [←Real.rpow_add' (abs_nonneg _) (by rw [sub_add_cancel]; exact h.pos.ne'),sub_add_cancel]

end Young

end Ricci5.A6
