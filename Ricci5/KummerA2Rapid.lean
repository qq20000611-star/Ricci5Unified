import Ricci5.KummerA2Space

/-! # Rapid majorants for convolution and translation derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def size (z : Y) := 1 + ‖z‖

theorem size_one (z : Y) : 1 ≤ size z := le_add_of_nonneg_right (norm_nonneg _)
theorem size_pos (z : Y) : 0 < size z := zero_lt_one.trans_le (size_one _)
theorem size_space (z : Y) : ‖z.2‖ ≤ size z :=
  (norm_snd_le z).trans (le_add_of_nonneg_left zero_le_one)
@[fun_prop] theorem size_cont : Continuous size := by unfold size; fun_prop

def Rapid (k : Field) := ∀ n : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ z, |k z| * size z ^ n ≤ C
variable {f g : Field}

theorem compact_rapid (a : Continuous f) (h : HasCompactSupport f) : Rapid f := by
  intro n
  obtain ⟨C,b⟩ := (h.mul_right (f':=fun z => size z ^ n)).exists_bound_of_continuous
    (a.mul (size_cont.pow n))
  refine ⟨max 1 C,le_max_left _ _,fun z => ?_⟩
  have u := (b z).trans (le_max_right 1 C)
  simpa only [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_pos (pow_pos (size_pos z) n)]
    using u

namespace Rapid
theorem add (a : Rapid f) (b : Rapid g) : Rapid (fun z => f z + g z) := by
  intro n
  obtain ⟨C,p,u⟩ := a n
  obtain ⟨D,q,v⟩ := b n
  refine ⟨C+D,by linarith,fun z => ?_⟩
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_pos (size_pos z) n).le).trans
    (by rw [add_mul]; exact add_le_add (u z) (v z))

theorem mul (a : Rapid f) {m : ℕ} {M : ℝ} (p : 1 ≤ M)
    (b : ∀ z, |g z| ≤ M * size z ^ m) : Rapid (fun z => f z * g z) := by
  intro n
  obtain ⟨C,q,u⟩ := a (m+n)
  refine ⟨C*M,one_le_mul_of_one_le_of_one_le q p,fun z => ?_⟩
  have u₀ := (pow_pos (size_pos z) n).le
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b z) (abs_nonneg _)) u₀).trans ?_
  convert mul_le_mul_of_nonneg_right (u z) (zero_le_one.trans p) using 1
  rw [pow_add]; ring

theorem mul_size (a : Rapid f) (m : ℕ) : Rapid (fun z => f z * size z ^ m) :=
  a.mul (m:=m) le_rfl (fun z => by rw [abs_of_pos (pow_pos (size_pos z) m),one_mul])

theorem shifted (a : Rapid f) (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ z y, ‖y‖ ≤ 1 → |f (z+y)| * size z ^ n ≤ C := by
  obtain ⟨C,c,u⟩ := a n
  refine ⟨C*2^n,one_le_mul_of_one_le_of_one_le c (one_le_pow₀ (by norm_num)),fun z y hy => ?_⟩
  have e : size z ≤ size (z+y)*2 := by
    have b := norm_sub_le (z+y) y
    rw [add_sub_cancel_right] at b
    unfold size
    linarith [norm_nonneg (z+y)]
  have h := pow_le_pow_left₀ (size_pos z).le e n
  rw [mul_pow] at h
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (u _) (by positivity)
end Rapid

end Ricci5.Kummer.AxisHeat
