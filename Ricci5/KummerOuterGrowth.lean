import Ricci5.KummerOuterParts

/-! # Rapid kernel bounds with polynomial growth and a moving singular axis -/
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

structure Growth (F : Field) (v : N) (n m : ℕ) (M : ℝ) : Prop where
  meas : Measurable F
  pos : 0 ≤ M
  order : m ≤ 3
  bound : ∀ y, 0 < radius v y → |F y| ≤ M * size y ^ n * (radius v y ^ m)⁻¹

theorem major (h : Growth F v n m M) (a : 0 ≤ C) (p : 0 < radius v y)
    {t : ℝ} (b : |t| * size y ^ (n+8) ≤ C) :
    ‖t*F y‖ ≤ C * M * weight v y := by
  have e := size_pos y
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul_of_nonneg_left (h.bound y p) (abs_nonneg _)).trans ?_
  calc
    _ = (|t| * size y ^ (n+8)) * M * ((size y ^ 8)⁻¹ * (radius v y ^ m)⁻¹) := by
      rw [pow_add]
      field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right b h.pos) (absorb h.order v y)
      (by positivity) (mul_nonneg a h.pos)

theorem Growth.integral (h : Growth F v n m M) (k : Rapid H) (u : Measurable H) :
    Integrable (fun y => H y * F y) := by
  obtain ⟨C,e,l⟩ := k (n+8)
  exact ((weight_int v).const_mul (C*M)).mono' (u.mul h.meas).aestronglyMeasurable
    ((regular_ae v).mono fun y p => major h (zero_le_one.trans e) p (l y))

theorem Growth.band (h : Growth F v n m M) (k : Band H) :
    Integrable (fun y => H y * F y) := h.integral k.rapid k.smooth.continuous.measurable

theorem bound (h : Growth F v n m M) (a : 0 ≤ C)
    (b : ∀ y, |H y| * size y ^ (n+8) ≤ C) :
    |∫ y, H y * F y| ≤ C*M*total := by
  have d := norm_integral_le_of_norm_le (μ:=volume)
    (f:=fun y => H y * F y) ((weight_int v).const_mul (C*M))
    ((regular_ae v).mono fun y p => major h a p (b y))
  rwa [Real.norm_eq_abs,integral_const_mul,weight_same] at d

def Moderate (F : Field) := ∃ v n m M, Growth F v n m M

theorem Moderate.band (h : Moderate F) (k : Band H) : Integrable (fun y => H y * F y) := by
  obtain ⟨_,_,_,_,q⟩ := h
  exact q.band k

theorem Moderate.scale (h : Moderate F) (c : ℝ) : Moderate (fun y => c * F y) := by
  obtain ⟨v,n,m,M,q⟩ := h
  refine ⟨v,n,m,|c| * M,q.meas.const_mul c,mul_nonneg (abs_nonneg _) q.pos,q.order,?_⟩
  intro y p
  rw [abs_mul]
  simp only [mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (q.bound y p) (abs_nonneg c)

end Ricci5.Outer
