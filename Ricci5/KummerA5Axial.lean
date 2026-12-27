import Ricci5.KummerA5Potential

/-! # The artificial transverse variables disappear exactly -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {f : Fn} {b : ℝ} {i : Ix} {y z : Y}

theorem same_value (p : Params) (f : Fn) (h : z.1 = y.1) (g : coord z.2 0 = coord y.2 0) :
    lifted p f z = lifted p f y := by
  by_cases a : z ∈ slab p.length
  · have q : y ∈ slab p.length := by
      change y.1 ∈ Icc _ _; rw [←h]; exact a
    rw [lifted_eq _ a,lifted_eq _ q,down,down,h,g]
  rw [lifted_off _ a,lifted_off _ (show y ∉ slab p.length from fun u => a (by
    change z.1 ∈ Icc _ _; rw [h]; exact u))]

theorem transverse (p : Params) (f : Fn) (b : ℝ) (w : Word) (a : i ≠ 0) (y : Y) (s : ℝ) :
    piece b (lifted p f) w (line y (dir (some i)) s) = piece b (lifted p f) w y := by
  have j (z : Y) : sample b (lifted p f) (line y (dir (some i)) s) z =
      sample b (lifted p f) y z := by
    apply same_value
    · rw [space_line]; rfl
    simp [space_line,coord,e,a.symm]
  simp only [piece,avg,j]

theorem transverse_zero (d : Data (lifted p f)) (s : 0 < b) (w : Word)
    (a : i ≠ 0) (y : Y) : piece b (lifted p f) (some i::w) y = 0 := by
  have e := piece_derivative s d w (some i) y
  simp only [transverse _ _ _ _ a] at e
  exact e.unique (hasDerivAt_const _ _)

theorem axial_trace (d : Data (lifted p f)) (y : Y) :
    trace₅ (potential p.base (lifted p f)) y = potential p.base (lifted p f) (sp 2) y := by
  unfold trace₅
  rw [Finset.sum_eq_single_of_mem (0:Ix) (Finset.mem_univ _)]
  · rfl
  intro i _ a
  simp only [potential,total,heatPart,second,transverse_zero d (scale_pos p.base_pos _) _ a,
    tsum_zero]

theorem duhamel_solves (d : Data (lifted p f)) : EqOn (heat p (duhamel p f)) f p.strip := by
  intro u x
  simp only [heat,duhamel,velocity,Pi.add_apply,lifted_up _ x,axial_trace d,flow_eq]
  rw [mul_add,add_sub_cancel_right,mul_div_cancel₀ _ p.speed.ne']

end Ricci5.Kummer.Terminal
