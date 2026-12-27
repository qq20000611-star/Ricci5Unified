import Ricci5.KummerA2Packets

/-! # Geometric lag scales and extension across the time slab -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def scale (B : ℝ) (n : ℕ) : ℝ := B * (1/2)^n

@[simp] theorem scale_zero (B : ℝ) : scale B 0 = B := by simp [scale]
theorem scale_succ (B : ℝ) (n : ℕ) : scale B (n+1) = scale B n / 2 := by
  simp [scale,pow_succ,div_eq_mul_inv,mul_assoc]
theorem scale_pos {B : ℝ} (p : 0 < B) (n : ℕ) : 0 < scale B n := by
  unfold scale
  positivity
theorem scale_le {B : ℝ} (p : 0 < B) (n : ℕ) : scale B n ≤ B :=
  mul_le_of_le_one_right p.le (pow_le_one₀ (by norm_num) (by norm_num))
theorem scale_lim (B : ℝ) : Tendsto (scale B) atTop (𝓝 0) := by
  simpa only [mul_zero] using! (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul B

def slab (T : ℝ) := {z : Y | z.1 ∈ Icc 0 T}
def extend (T : ℝ) (F : Field) := (slab T).indicator F

variable {T M : ℝ} {F : Field}

theorem slab_meas (T : ℝ) : MeasurableSet (slab T) :=
  measurable_fst measurableSet_Icc

theorem ext_eq (F : Field) {z : Y} (p : z ∈ slab T) : extend T F z = F z :=
  indicator_of_mem p F
theorem ext_out (F : Field) {z : Y} (p : z ∉ slab T) : extend T F z = 0 :=
  indicator_of_notMem p F
theorem ext_past (T : ℝ) (F : Field) : Past (extend T F) :=
  fun _ h => ext_out F fun p => (not_le.mpr h) p.1

theorem ext_bound (m : 0 ≤ M) (e : ∀ z ∈ slab T, |F z| ≤ M) (z : Y) :
    |extend T F z| ≤ M := by
  by_cases s : z ∈ slab T
  · rw [ext_eq F s]; exact e z s
  · rw [ext_out F s,abs_zero]; exact m

theorem ext_data (m : 0 ≤ M) (e : ∀ z ∈ slab T, |F z| ≤ M)
    (f : ContinuousOn F (slab T)) : Data (extend T F) :=
  by
  classical
  exact ⟨f.measurable_piecewise (g:=fun _ => 0) continuous_const.continuousOn (slab_meas T),max 1 M,le_max_left _ _,
    fun z => (ext_bound m e z).trans (le_max_right _ _)⟩

theorem ext_cont (f : ContinuousOn F (slab T)) : ContinuousOn (extend T F) (slab T) :=
  f.congr (fun _ h => ext_eq _ h)

theorem ext_along {i : Ix} {G : Field}
    (a : ∀ z ∈ slab T, HasDerivAt (fun s => F (line z (dir (some i)) s)) (G z) 0) :
    Along (some i) (extend T F) (extend T G) := by
  intro z
  have j (s : ℝ) : line z (dir (some i)) s ∈ slab T ↔ z ∈ slab T := by
    simp [line,dir,slab]
  by_cases h : z ∈ slab T
  · simp only [ext_eq _ h,ext_eq _ ((j _).mpr h)]
    exact a z h
  simp only [ext_out _ h,ext_out _ (mt (j _).mp h)]
  exact hasDerivAt_const _ _

end Ricci5.Kummer.AxisHeat
