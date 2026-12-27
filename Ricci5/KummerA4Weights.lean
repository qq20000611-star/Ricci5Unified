import Ricci5.KummerA4Aperture

/-! # Shrinking all positive derivative and Hölder weights by one common factor -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {d r L M K m : ℝ} {D : Set Point} {U : Jet}

theorem compress_power (p : Params) (h : 0 < r) (a : 0 < L) (b : L ≤ r) (i : 1 ≤ d) :
    r^((p.n:ℝ)-d)*L^d ≤ r^((p.n:ℝ)-1)*L := by
  have j := Real.rpow_le_rpow a.le b (sub_nonneg.mpr i)
  calc
    _ = r^((p.n:ℝ)-d) * (L^(d-1)*L) := by rw [Real.rpow_sub a,Real.rpow_one,div_mul_cancel₀ _ a.ne']
    _ ≤ r^((p.n:ℝ)-d) * (r^(d-1)*L) := by gcongr
    _ = _ := by rw [←mul_assoc,←Real.rpow_add h,sub_add_sub_cancel]

theorem compress_scale (h : 0 < r) (a : 0 < L) (b : 2*L ≤ r)
    (k : L = K*r^2) (g : 0 ≤ M) (s : 16*M*K ≤ m)
    (i : 1 ≤ d) : M*r^((p.n:ℝ)-d)*(2*L)^d ≤ m*r^p.k/8 := by
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (compress_power p h (by positivity) b i) g).trans
  rw [k,Real.rpow_sub h,Real.rpow_one,Real.rpow_natCast,Params.k,pow_succ r p.n]
  have e := mul_le_mul_of_nonneg_right s (show 0 ≤ r^p.n*r by positivity)
  calc
    _ = (16*M*K)*(r^p.n*r)/8 := by field_simp; ring
    _ ≤ _ := by linarith

def Compressed (p : Params) (r L M V : ℝ) :=
  ∀ d : ℝ, 1 ≤ d → M*r^((p.n:ℝ)-d)*(2*L)^d ≤ V/8

theorem Compressed.reading {V : ℝ} (h : Compressed p r L M V)
    (a : 0 < L) (k : 0 < r) (n : 0 ≤ M) (g : 0 ≤ V) (i : 1 ≤ d) :
    M*r^((p.n:ℝ)-d) ≤ 3*V*L^(0-d) := by
  have b := h d i
  rw [zero_sub,Real.rpow_neg a.le,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow a.le (by linarith : L ≤ 2*L) (by linarith : 0 ≤ d))
    (by positivity)) (b.trans (by linarith))

theorem Compressed.full {V : ℝ} (h : Compressed p r L M V)
    (a : 0 < L) (k : 0 < r) (n : 0 ≤ M) (g : 0 ≤ V)
    (s : Full D U p.α p.n r M) (v : Bdd D (U .v) (3*V)) :
    Full D U p.α 0 L (3*V) := by
  have y := h.reading a k n g (show (1:ℝ) ≤ 2+p.α by linarith [p.holder.pos])
  rw [←sub_sub,←sub_sub] at y
  refine ⟨fun i => ?_,s.hess.mono y,s.rate.mono y,s.tick.mono y⟩
  by_cases l : i = .v
  · subst i; simpa only [deg,sub_zero,Real.rpow_zero,mul_one] using v
  exact (s.sup i).mono (h.reading a k n g (by cases i <;> norm_num [deg] at *))

end Ricci5.Kummer.Terminal
