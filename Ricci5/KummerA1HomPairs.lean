import Ricci5.KummerA1HomSize

/-! # Parabolic distances large or small compared with the time to extinction -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

variable {F G : Scalar} {a p q d r h c : ℝ} {z y x : Y} {i : Dir} {n : ℕ}

theorem width_pair (e : z ∈ past) (l : y ∈ past) (j : Near z y h)
    (k : width z ≤ h) : width y ≤ 2*h := by
  have m := pow_le_pow_left₀ (width_pos e).le k 2
  nlinarith [width_sq e,width_sq l,(abs_le.mp j.time).1,j.nn]

theorem width_path (e : z ∈ past) (l : y ∈ past) (v : h ≤ width z)
    (w : h ≤ width y) (k : 0 < h) {t : ℝ} (j : t ∈ Icc (0:ℝ) 1) :
    h ≤ width (path z y t) := by
  have m := width_sq (path_in past_convex e l j)
  rw [path_eq] at m ⊢
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul] at m
  have a : h^2 ≤ -z.1 := (pow_le_pow_left₀ k.le v 2).trans_eq (width_sq e)
  have b : h^2 ≤ -y.1 := (pow_le_pow_left₀ k.le w 2).trans_eq (width_sq l)
  have p := width_pos (path_in past_convex e l j)
  rw [path_eq] at p
  nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr j.2),mul_le_mul_of_nonneg_left b j.1]

def Short (d : ℝ) (F : Scalar) (z y : Y) (h : ℝ) (C : ℝ) :=
  |F y-F z| ≤ C*h^d

theorem Hom.far (f : Hom d F) (s : 0 < d) :
    ∃ C, 0 < C ∧ ∀ z ∈ past, ∀ y ∈ past, ∀ h, 0 < h → width z ≤ 2*h → width y ≤ 2*h →
      Short d F z y h C := by
  obtain ⟨C,c,b⟩ := f.size
  refine ⟨2*(C*2^d),by positivity,fun z u y v h k l j => ?_⟩
  have t (x : Y) (e : x ∈ past) (m : width x ≤ 2*h) : |F x| ≤ C*2^d*h^d := by
    rw [mul_assoc,←Real.mul_rpow (by norm_num) k.le]
    exact (b _ e).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (width_pos e).le m s.le) c.le)
  unfold Short
  rw [mul_assoc 2, two_mul]
  exact (abs_sub _ _).trans (add_le_add (t y v j) (t z u l))

end Sharp

end Ricci5.Kummer.AxisChart
