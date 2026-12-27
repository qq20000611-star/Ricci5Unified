import Ricci5.KummerB3Terminal

/-! # Backward cylinders for the parabolic distance |Δz| + √|Δt| -/
noncomputable section
namespace Ricci5.Kummer.Projection
open Real Set

abbrev Axial := ℝ × ℝ
def pd (x y : Axial) : ℝ := |x.1-y.1| + √|x.2-y.2|
def back (x : Axial) (r : ℝ) := {y : Axial | y.2 ≤ x.2 ∧ pd x y ≤ r}
def radius (T : ℝ) (x : Axial) := √(x.1^2+(T-x.2))
def zoom (x : Axial) (r : ℝ) (u : Axial) : Axial := (x.1 + r*u.1, x.2+r^2*u.2)

/-- Equivalent to bounding both summands of the scaled norm by K. -/
structure ParBound (S : Set Axial) (r α : ℝ) (f : Axial → ℝ) (K : ℝ) : Prop where
  value : ∀ x ∈ S, |f x| ≤ K
  osc : ∀ x ∈ S, ∀ y ∈ S, |f x-f y| ≤ K*(pd x y/r)^α

variable {x y z u : Axial} {r T : ℝ}
theorem pd_nn (x y : Axial) : 0 ≤ pd x y := by unfold pd; positivity
theorem pd_symm (x y : Axial) : pd x y = pd y x := by
  unfold pd; rw [abs_sub_comm x.1, abs_sub_comm x.2]
@[simp] theorem pd_self (x : Axial) : pd x x = 0 := by simp [pd]
theorem pd_triangle (x y z : Axial) : pd x z ≤ pd x y + pd y z := by
  have h : √|x.2-z.2| ≤ √|x.2-y.2| + √|y.2-z.2| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq,sq_sqrt (abs_nonneg _),sq_sqrt (abs_nonneg _)]
    linarith [abs_sub_le x.2 y.2 z.2,
      show 0≤√|x.2-y.2| * √|y.2-z.2| by positivity]
  unfold pd; linarith [abs_sub_le x.1 y.1 z.1]

theorem pd_zero_iff : pd x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ pd_self _⟩
  have hx := abs_nonneg (x.1-y.1)
  have ht := sqrt_nonneg |x.2-y.2|
  unfold pd at h
  apply Prod.ext
  · exact sub_eq_zero.mp <| abs_eq_zero.mp (by linarith)
  · have h' : √|x.2-y.2| = 0 := by linarith
    exact sub_eq_zero.mp <| abs_eq_zero.mp (by rw [← sq_sqrt (abs_nonneg _),h']; norm_num)

theorem mem_back (x : Axial) (hr : 0 ≤ r) : x ∈ back x r := ⟨le_rfl, by simpa⟩
theorem radius_nn (T : ℝ) (x : Axial) : 0 ≤ radius T x := sqrt_nonneg _
theorem radius_sq (hx : x.2 ≤ T) : (radius T x)^2 = x.1^2+(T-x.2) :=
  sq_sqrt (add_nonneg (sq_nonneg _) (sub_nonneg.mpr hx))
theorem radius_pos (hx : x.2 < T) : 0 < radius T x :=
  sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr hx))
theorem abs_space (hx : x.2 ≤ T) : |x.1| ≤ radius T x := by
  rw [← sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sub_nonneg.mpr hx))
theorem radius_lipschitz (_hx : x.2 ≤ T) (hy : y.2 ≤ T) :
    radius T x ≤ radius T y + pd x y := by
  have k : x.1^2 ≤ (radius T y+|x.1-y.1|)^2 - (T-y.2) := by
    have H := abs_sub_le x.1 y.1 0
    simp only [sub_zero] at H
    have hm := mul_le_mul_of_nonneg_right (abs_space hy) (abs_nonneg (x.1-y.1))
    have hk := pow_le_pow_left₀ (abs_nonneg _) H 2
    rw [sq_abs, add_sq, sq_abs, sq_abs] at hk
    rw [add_sq, radius_sq hy,sq_abs]
    linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (radius_nn _ _) (pd_nn _ _),?_⟩
  unfold pd
  rw [← add_assoc,add_sq,sq_sqrt (abs_nonneg _)]
  have hm := mul_nonneg (add_nonneg (radius_nn T y) (abs_nonneg (x.1-y.1)))
    (sqrt_nonneg |x.2-y.2|)
  linarith [neg_le_abs (x.2-y.2)]

theorem radius_compare (hx : x.2 ≤ T) (hy : y.2 ≤ T) (h : pd x y ≤ radius T x / 2) :
    radius T x ≤ 2*radius T y ∧ radius T y ≤ 2*radius T x := by
  have h' := radius_lipschitz hy hx
  rw [pd_symm] at h'
  constructor <;> linarith [radius_lipschitz hx hy,radius_nn T x]

@[simp] theorem zero_zoom (x : Axial) (r : ℝ) : zoom x r (0,0) = x := by simp [zoom]
theorem pd_zoom (x : Axial) (hr : 0 ≤ r) (u v : Axial) :
    pd (zoom x r u) (zoom x r v) = r * pd u v := by
  unfold pd zoom
  simp only [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hr, abs_of_nonneg
    (sq_nonneg r), Real.sqrt_mul (sq_nonneg r), sqrt_sq hr]
  ring

theorem zoom_in (x : Axial) (hr : 0 ≤ r) {b : ℝ} (hu : u ∈ back (0,0) b) :
    zoom x r u ∈ back x (r*b) := by
  refine ⟨?_,?_⟩
  · have h : u.2 ≤ 0 := hu.1
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) h)
  · have H := pd_zoom x hr (0,0) u
    rw [zero_zoom] at H
    rw [H]; exact mul_le_mul_of_nonneg_left hu.2 hr

end Ricci5.Kummer.Projection
