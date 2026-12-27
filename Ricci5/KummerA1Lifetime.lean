import Ricci5.KummerA1Quantitative

/-! # Normalizing a preterminal point by its time to extinction -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

variable {F G : Scalar} {a p q d r h c : ℝ} {z y x : Y} {i : Dir} {n : ℕ}

def past : Set Y := {z | z.1 < 0}
abbrev unitCyl := cyl (-1) 0 1
def width (z : Y) := Real.sqrt (-z.1)

instance past_open : OpenD past := ⟨isOpen_lt continuous_fst continuous_const⟩

theorem past_convex : Convex ℝ past := by
  rw [show past = (Iio (0:ℝ) ×ˢ (univ : Set E)) by ext; simp [past]]
  exact (convex_Iio _).prod convex_univ

theorem in_past (e : z ∈ unitCyl) : z ∈ past := e.1.2

theorem width_pos (e : z ∈ past) : 0 < width z :=
  Real.sqrt_pos.mpr (neg_pos.mpr e)
theorem width_sq (e : z ∈ past) : width z ^ 2 = -z.1 :=
  Real.sq_sqrt (neg_nonneg.mpr (le_of_lt e))
theorem width_le (e : z ∈ unitCyl) : width z ≤ 1 := by
  nlinarith [width_sq (in_past e), show -1 < z.1 from e.1.1]

theorem δ_past (u : 0 < r) (e : z ∈ past) : δ r z ∈ past :=
  mul_neg_of_pos_of_neg (sq_pos_of_pos u) e

theorem width_δ (u : 0 < r) (z : Y) : width (δ r z) = r * width z := by
  simp only [width,δ,←mul_neg,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq u.le]

theorem width_cont : Continuous width := by unfold width; fun_prop

theorem width_smooth : Smooth past width := by
  intro z e
  exact (contDiffAt_fst.neg).sqrt (neg_ne_zero.mpr (ne_of_lt e))

theorem at_slice (e : z ∈ past) : (δ (width z)⁻¹ z).1 = -1 := by
  change (width z)⁻¹ ^ 2 * z.1 = -1
  rw [inv_pow,width_sq e,inv_neg,neg_mul,inv_mul_cancel₀ (ne_of_lt e)]

theorem dilate_line (r : ℝ) (z : Y) (i : Dir) (t : ℝ) :
    δ r (line z (dir i) t) = line (δ r z) (r^cost i • dir i) t := by
  simp only [line,δ_add,δ_smul,δ_dir]

end Sharp

end Ricci5.Kummer.AxisChart
