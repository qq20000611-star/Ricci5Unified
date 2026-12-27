import Ricci5.KummerA1FrozenNorm

/-! # Parabolic substitution on a fixed backward box -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p q c r h S T R U : ℝ} {F G : Scalar} {k n : ℕ}
  {z y x : Y} {w : Word}



def zoom (z y : Y) := z + δ (rad z) y

def modelBox := { y : Y | Near 0 y (1/8) ∧ y.1 ≤ 0 }

theorem zoom_time (z y : Y) : (zoom z y).1 = z.1 + rad z^2 * y.1 := rfl
theorem zoom_space (z y : Y) : (zoom z y).2 = z.2 + rad z • y.2 := rfl
@[simp] theorem zoom_zero (z) : zoom z 0 = z := by simp [zoom,δ]

theorem zoom_near (z : Y) (l : Near x y h) : Near (zoom z x) (zoom z y) (rad z*h) := by
  constructor
  · rw [zoom_space,zoom_space,add_sub_add_left_eq_sub,←smul_sub,norm_smul,
      Real.norm_of_nonneg (rad_nn _)]
    exact mul_le_mul_of_nonneg_left l.space (rad_nn _)
  rw [zoom_time,zoom_time,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),
    mul_pow]
  exact mul_le_mul_of_nonneg_left l.time (sq_nonneg _)

theorem zoom_mem (z : Y) (v : y ∈ modelBox) : zoom z y ∈ back z := by
  have m := zoom_near z v.1
  rw [zoom_zero,mul_one_div] at m
  refine ⟨m,?_⟩
  rw [zoom_time]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) v.2)

theorem zoom_smooth (z : Y) : ContDiff ℝ ∞ (zoom z) := by
  unfold zoom δ
  fun_prop

theorem zoom_line (z y : Y) (i : Dir) (t : ℝ) :
    zoom z (line y (dir i) t) = line (zoom z y) (rad z^cost i • dir i) t := by
  simp [zoom,line,δ_dir,add_assoc]

theorem Smooth.zoomed (f : Smooth D F) (z : Y) :
    Smooth ((zoom z) ⁻¹' D) (F ∘ zoom z) :=
  fun y e => (f _ e).comp y (zoom_smooth z).contDiffAt

theorem Smooth.zoom_pd (f : Smooth D F) (i : Dir) (v : zoom z y ∈ D) :
    pd i (F ∘ zoom z) y = rad z^cost i * pd i F (zoom z y) := by
  apply (f.zoomed z).read i v
  simp only [Function.comp_apply,zoom_line]
  have t : line (zoom z y) (rad z^cost i • dir i) 0 ∈ D := by simpa using v
  simpa only [Function.comp_def,line_zero,map_smul,smul_eq_mul,pd] using!
    (f.diff t).hasFDerivAt.comp_hasDerivAt 0 (line_diff _ _ 0)

end Ricci5.Kummer.AxisChart
