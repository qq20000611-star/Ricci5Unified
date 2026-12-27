import Ricci5.KummerA2Derivatives
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Convolution against bounded Borel data using normalized variables -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

structure Data (F : Field) : Prop where
  meas : Measurable F
  bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ z, |F z| ≤ M

def sample (b : ℝ) (F : Field) (z y : Y) := F (z - δ b y)

def avg (b : ℝ) (K F : Field) (z : Y) := ∫ y, K y * sample b F z y

variable {K F G : Field} {b : ℝ} {z : Y} {i : Dir}

theorem Data.sample (h : Data F) (b : ℝ) (z : Y) : Data (AxisHeat.sample b F z) := by
  obtain ⟨M,m,e⟩ := h.bound
  exact ⟨h.meas.comp (continuous_const.sub (continuous_δ b)).measurable,M,m,fun y => e _⟩

theorem Data.integrable (h : Data F) (k : Continuous K) (r : Rapid K) :
    Integrable (fun z => K z * F z) := by
  obtain ⟨M,_,m⟩ := h.bound
  apply ((r.integrable k.measurable).abs.mul_const M).mono'
    (k.measurable.mul h.meas).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left (m _) (abs_nonneg _)

namespace Kernel
variable (k : Kernel K)
include k
theorem zero : Rapid K := k.rapid []
theorem pd (i : Dir) : Kernel (AxisHeat.pd i K) := by
  refine ⟨smooth_pd k.smooth i,fun w => ?_⟩
  rw [←pd_jet k.smooth]
  exact k.rapid (i::w)
theorem jet (w : Word) : Kernel (AxisHeat.jet K w) :=
  ⟨smooth_jet k.smooth w,fun u => by rw [←jet_append]; exact k.rapid _⟩
theorem integrable (f : Data F) (b : ℝ) (z : Y) :
    Integrable (fun y => K y * AxisHeat.sample b F z y) :=
  (f.sample b z).integrable k.smooth.continuous k.zero

theorem estimate (b : ℝ) (z : Y) (F : Field) (M : ℝ) {n : ℕ}
    (j : ∀ y, |AxisHeat.sample b F z y| ≤ M * size y ^ n) :
    |avg b K F z| ≤ M * mass K n :=
  envelope k.zero k.smooth.continuous.measurable n M j
end Kernel

theorem avg_translate (K F : Field) (z v : Y) (b : ℝ) :
    avg b K F (z + δ b v) = ∫ y, K (y+v) * sample b F z y := by
  rw [avg,←integral_add_right_eq_self _ v]
  simp only [sample,δ_add,add_sub_add_right_eq_sub]

end Ricci5.Kummer.AxisHeat
