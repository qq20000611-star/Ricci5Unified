import Ricci5.KummerA1GapTime

/-! # Contradiction to the stronger time exponent using two preterminal times -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

open scoped Matrix
variable {F H Z : Scalar} {G : MF Ix} {A M P Q : MF N} {D : Set Y} {a d r c ε S T L : ℝ}
  {i j l : N} {b : Ix} {z y : Y} {W : VF Ix} {φ : Position}
open scoped Matrix.Norms.Frobenius

theorem tiny (s : S < 0) {B C : ℝ} (b : 0 < B) (c : 0 < C) :
    ∃ r : ℝ, 0 < r ∧ S < -(r^2) ∧ C*r < B := by
  have m := neg_pos.mpr s
  obtain ⟨r,u,v⟩ := exists_between (lt_min (Real.sqrt_pos.mpr m) (div_pos b c))
  obtain ⟨k,j⟩ := lt_min_iff.mp v
  refine ⟨r,u,?_,by rw [mul_comm]; exact (lt_div_iff₀ c).mp j⟩
  have e := Real.sq_sqrt m.le
  nlinarith

theorem half_degree (u : 0 < r) (a : ℝ) : (r^2)^(a/2) = r^a := by
  rw [←Real.rpow_two,←Real.rpow_mul u.le, show 2*(a/2)=a by ring]

theorem no_tick (p : Fraction a) (s : S < 0) (w : 0 < L) (v : 0 < c)
    (h : ∀ t ∈ Ioo S 0, F (pin t (L/2)) = c * (-t)^(a/2)) :
    ¬ Kt (cyl S 0 L) a F := by
  rintro ⟨C,g,t⟩
  have n := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) p.pos
  obtain ⟨r,u,j,m⟩ := tiny s (mul_pos v (sub_pos.mpr n)) g
  have y : -(r^2) ∈ Ioo S 0 := ⟨j,neg_neg_of_pos (by positivity)⟩
  have x : -((1/2*r)^2) ∈ Ioo S 0 := ⟨by nlinarith,neg_neg_of_pos (by positivity)⟩
  have a' : |L/2| < L := by rw [abs_of_pos (by positivity)]; linarith
  have l : Near (pin (-((1/2*r)^2)) (L/2)) (pin (-(r^2)) (L/2)) r :=
    ⟨by simp [pin,u.le], by simp only [pin]; exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩⟩
  have k := t (pin_in x a') (pin_in y a') u l rfl
  rw [h _ y,h _ x,neg_neg,neg_neg,half_degree u,half_degree (by positivity),
    Real.mul_rpow (by norm_num) u.le,Real.rpow_add u,Real.rpow_one] at k
  have b := mul_lt_mul_of_pos_right m (Real.rpow_pos_of_pos u a)
  nlinarith only [b, (le_abs_self _).trans k]

end Sharp

end Ricci5.Kummer.AxisChart
