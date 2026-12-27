import Ricci5.KummerB4Rows

/-! # The same Hölder loss controls the near and far cases -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Testing
open MeasureTheory Real
variable {U I J : Type*} [MeasurableSpace U] {μ : Measure U} {α K : ℝ}

namespace Rows
variable {y : Rows I U J} 
def inflation (y : Rows I U J) (α : ℝ) := max 1 (2/y.c^α)
omit [MeasurableSpace U] in
theorem one (y : Rows I U J) (α : ℝ) : 1 ≤ y.inflation α := le_max_left _ _

variable {F : J → U → ℝ}
def observed (F : J → U → ℝ) (q : J × U) := F q.1 q.2

variable (h : (y.samples α).Bound Scale.bill (observed F))
include h

omit [MeasurableSpace U] in
theorem supremum (i : Points I) (x : U) :
    ‖F (y.point i) x‖ ≤ H.cost h * (y.r i.1 x).bill := by
  rcases i with ⟨i,b⟩
  simpa only [samples,observed,Function.comp_apply,ite_self] using H.val h ((i,x,b),b)

omit [MeasurableSpace U] in
theorem nearby (i : I) (x : U) (e : y.near i x) :
    ‖F (y.point (i,true)) x - F (y.point (i,false)) x‖ ≤
      H.cost h * (y.r i x).bill * y.short α i x := by
  simpa only [samples,observed,Function.comp_apply,ite_eq_left e] using H.diff h (i,x,true)

omit [MeasurableSpace U] in
theorem local_pair (e : 0 ≤ α) (i : I) (x : U) :
    ‖F (y.point (i,true)) x - F (y.point (i,false)) x‖ ≤
      H.cost h * y.inflation α * (y.r i x).bill * y.short α i x := by
  by_cases u : y.near i x
  · apply (nearby h i x u).trans
    have l : 0 ≤ y.short α i x := (y.samples α).d.nonneg (i,x,false)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (H.pos h).le (y.one α))
        (y.r i x).bill_pos.le) l
  have w : y.c^α ≤ y.short α i x := rpow_le_rpow y.pos.le
    ((le_div_iff₀ (y.r i x).s0).mpr (le_of_not_ge u)) e
  have r : 2 ≤ y.inflation α*y.short α i x :=
    ((div_le_iff₀ (rpow_pos_of_pos y.pos α)).mp (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left w (zero_le_one.trans (y.one _)))
  apply ((norm_sub_le _ _).trans (add_le_add (supremum h (i,true) x)
    (supremum h (i,false) x))).trans
  convert mul_le_mul_of_nonneg_left r (mul_nonneg (H.pos h).le (y.r i x).bill_pos.le) using 1 <;> ring
end Rows
end Testing

end Ricci5.Kummer.Residual
