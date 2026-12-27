import Ricci5.KummerA2PacketBounds
import Ricci5.KummerA2Graded

/-! # Quantitative rough forcing, extended by zero beyond both ends of the slab -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

structure Rough (T a M : ℝ) (F : Field) : Prop where
  frac : Fraction a
  nn : 0 ≤ M
  off : ∀ z ∉ slab T, F z = 0
  sup : Bdd (slab T) F M
  osc : Osc (slab T) F a M

variable {w : Word} {F : Field} {T b a M : ℝ} {z : Y}

theorem sample_pair (d : 0 < b) (z y : Y) :
    Near ((z - δ b y).1,z.2) (z - δ b y) (b * size y) := by
  constructor
  · simp only [Prod.snd_sub,δ,sub_right_comm z.2 _ z.2,sub_self,zero_sub,norm_neg,
      norm_smul,Real.norm_eq_abs,abs_of_pos d]
    exact mul_le_mul_of_nonneg_left (size_space _) d.le
  · simp [sq_nonneg]

theorem extend_rough (p : Fraction a) (c : 0 ≤ M) (h : Bdd (slab T) F M)
    (u : Osc (slab T) F a M) : Rough T a M (extend T F) := by
  refine ⟨p,c,fun _ s => ext_out _ s,fun z s => ?_,?_⟩
  · rw [ext_eq F s]; exact h z s
  · intro z x y t b r j
    rw [ext_eq F x,ext_eq F t]
    exact u x t r j

namespace Rough
variable (h : Rough T a M F)
include h

theorem past : Past F := fun z j => h.off z (fun e => not_le.mpr j e.1)
theorem bound (z : Y) : |F z| ≤ M := by
  by_cases p : z ∈ slab T
  · exact h.sup z p
  rw [h.off _ p,abs_zero]; exact h.nn

theorem cont : ContinuousOn F (slab T) := h.osc.cont h.frac.pos

theorem data : Data F := by
  have e : extend T F = F := by
    funext z
    by_cases j : z ∈ slab T
    · exact ext_eq _ j
    rw [ext_out _ j,h.off _ j]
  rw [←e]
  exact ext_data h.nn h.sup h.cont

theorem frozen (d : 0 < b) (z y : Y) :
    |sample b F z y - sample b (freeze F z.2) z y| ≤ M * b^a * size y ^ 2 := by
  have r := size_pos y
  have c := h.nn
  change |F (z - δ b y) - F ((z - δ b y).1,z.2)| ≤ _
  by_cases s : z - δ b y ∈ slab T
  · have l := h.osc (z:=((z - δ b y).1,z.2)) s s (mul_pos d r) (sample_pair d z y)
    rw [Real.mul_rpow d.le r.le,←mul_assoc] at l
    exact l.trans (mul_le_mul_of_nonneg_left
      (size_rpow (by linarith [h.frac.lt]) y) (by positivity))
  rw [h.off _ s,h.off ((z - δ b y).1,z.2) s,sub_zero,abs_zero]
  positivity

theorem rate (s : HasSpace w) (j : degree w ≤ 5) :
    Rate (heatPart F) w (orders 2 a w) (kernelCost * M) := by
  intro b d x
  simpa only [heatPart,orders,Nat.cast_ofNat] using diff_packet d h.nn h.data s j (h.frozen d x)

end Rough

end Ricci5.Kummer.AxisHeat
