import Ricci5.KummerOuterGrowth

/-! # Polynomial data under parabolic scaling and exchange of a coordinate derivative -/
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

theorem size_sample (z y : Y) (p : 0 < b) :
    size (z - δ b y) ≤ (size z + b^2+b)*size y := by
  have a : ‖δ b y‖ ≤ (b^2+b) * ‖y‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖b^2*y.1‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (sq_nonneg b)]
      exact mul_le_mul (le_add_of_nonneg_right p.le) (norm_fst_le y) (norm_nonneg _) (by positivity)
    change ‖b • y.2‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg p.le]
    exact mul_le_mul (le_add_of_nonneg_left (sq_nonneg _)) (norm_snd_le y)
      (norm_nonneg _) (by positivity)
  unfold size
  nlinarith [norm_sub_le z (δ b y),mul_nonneg (norm_nonneg z) (norm_nonneg y),norm_nonneg y]

theorem measurable_sample (h : Measurable F) (b : ℝ) (z : Y) : Measurable (sample b F z) :=
  h.comp (continuous_const.sub (continuous_δ b)).measurable

theorem Growth.sampled (f : Growth F 0 n m M) (z : Y) (u : 0 < b) :
    Growth (sample b F z) (b⁻¹ • off z.2) n m (M * (size z + b^2+b)^n * (b^m)⁻¹) := by
  have a := f.pos
  have d := size_pos z
  refine ⟨measurable_sample f.meas b z,by positivity,f.order,?_⟩
  intro y p
  unfold sample
  apply (f.bound _ (by rw [radius_delta z u]; positivity)).trans
  rw [radius_delta z u,mul_pow,mul_inv]
  have e := pow_le_pow_left₀ (size_pos _).le (size_sample z y u) n
  rw [mul_pow] at e
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e a)
    (by positivity : 0 ≤ (b^m)⁻¹ * (radius (b⁻¹ • off z.2) y ^ m)⁻¹)).trans_eq (by ring)

def Order (F : Field) := ∃ n m M, Growth F 0 n m M

theorem Order.sampled (f : Order F) (z : Y) (u : 0 < b) : Moderate (sample b F z) := by
  obtain ⟨n,m,M,f⟩ := f
  exact ⟨_,n,m,_,f.sampled z u⟩

def Derives (T : ℝ) (i : Dir) (F G : Field) :=
  ∀ y : Y, y.1 < T → 0 < radius 0 y → HasLineDerivAt ℝ F (G y) y (dir i)

theorem Derives.sampled (e : Derives T i F G) (u : 0 < b) (a : z.1 ≤ T) (l : y.1 ∈ window)
    (q : 0 < radius (b⁻¹ • off z.2) y) :
    HasLineDerivAt ℝ (sample b F z) (-(b^cost i) * sample b G z y) y (dir i) := by
  have h := e (z-δ b y)
    (lt_of_lt_of_le (sub_lt_self z.1 (mul_pos (sq_pos_of_pos u) (window_pos l))) a)
    (by rw [radius_delta z u]; positivity)
  unfold HasLineDerivAt at *
  have d := h.scomp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul (-(b^cost i))) (by simp)
  simp only [mul_one,smul_eq_mul] at d
  refine d.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply,sample,δ_add,δ_smul,δ_dir,neg_mul,neg_smul,mul_comm t,
    ← mul_smul]
  congr 1
  abel

end Ricci5.Outer
