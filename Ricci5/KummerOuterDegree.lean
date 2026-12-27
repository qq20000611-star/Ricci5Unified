import Ricci5.KummerOuterExtend

/-! # Parabolic growth bounds at arbitrary averaging scales -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

def gauge (z : Y) := max (Real.sqrt |z.1|) ‖z.2‖

theorem gauge_nonneg (z : Y) : 0 ≤ gauge z := le_max_of_le_right (norm_nonneg _)
@[simp] theorem gauge_zero : gauge 0 = 0 := by simp [gauge]

theorem gauge_le (z : Y) : gauge z ≤ size z := by
  apply max_le _ (size_space z)
  have h : |z.1| ≤ size z := by
    rw [←Real.norm_eq_abs]; exact (norm_fst_le _).trans (le_add_of_nonneg_left zero_le_one)
  exact (Real.sqrt_le_iff.mpr ⟨(size_pos _).le,h.trans (by nlinarith [size_one z])⟩)

theorem gauge_sub (z y : Y) : gauge (z - y) ≤ gauge z + gauge y := by
  have a := gauge_nonneg z
  have b := gauge_nonneg y
  apply max_le
  · have l (x : Y) : |x.1| ≤ gauge x ^ 2 :=
      (Real.sqrt_le_iff.mp (le_max_left (Real.sqrt |x.1|) ‖x.2‖)).2
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg a b,(abs_sub _ _).trans
      ((add_le_add (l z) (l y)).trans (by nlinarith))⟩
  exact (norm_sub_le z.2 y.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem dilation (h : 0 < b) (y : Y) : gauge (δ b y) = b * gauge y := by
  simp only [gauge,δ,abs_mul,abs_pow,abs_of_pos h,Real.sqrt_mul (sq_nonneg b),
    Real.sqrt_sq h.le,norm_smul,Real.norm_of_nonneg h.le,mul_max_of_nonneg _ _ h.le]

structure Power (F : Field) (d c M : ℝ) : Prop where
  measurable : Measurable F
  pos : 0 ≤ M
  floor : 0 ≤ d
  degree : 0 ≤ c+1
  bound : ∀ y, 0 < radius 0 y → |F y| ≤ M * (d + gauge y)^(c+1) / radius 0 y

theorem Power.sampled (f : Power F d c M) (p : 0 < b) (u : d + gauge z ≤ b) (h : c+1 ≤ n) :
    Growth (sample b F z) (b⁻¹ • off z.2) n 1 (M * 2^(c+1) * b^c) := by
  have l := f.pos
  refine ⟨measurable_sample f.measurable _ _,by positivity,by decide,?_⟩
  intro y k
  have a := size_pos y
  have j : d + gauge (z - δ b y) ≤ 2*b*size y := by
    have e := gauge_sub z (δ b y)
    rw [dilation p] at e
    nlinarith [gauge_le y,size_one y]
  have q := Real.rpow_le_rpow (add_nonneg f.floor (gauge_nonneg _)) j f.degree
  rw [Real.mul_rpow (by positivity) a.le,Real.mul_rpow (by norm_num) p.le,
    Real.rpow_add_one p.ne' c] at q
  have r : size y ^ (c+1) ≤ size y ^ n := (Real.rpow_le_rpow_of_exponent_le (size_one _) h).trans_eq
    (Real.rpow_natCast _ n)
  rw [sample]
  refine (f.bound _ (by rw [radius_delta z p]; positivity)).trans ?_
  rw [radius_delta z p,pow_one]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q l)
    (by positivity : 0 ≤ b * radius (b⁻¹ • off z.2) y)).trans ?_
  rw [div_eq_mul_inv,mul_inv]
  field_simp
  gcongr
  exact radius_nonneg _ _

end Ricci5.Outer
