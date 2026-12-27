import Ricci5.KummerAnnularMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The radial functions on a shell of arbitrary physical length r.
Here t=(a/r)^4 and s=r²/S. The second parameter may be capped on a shell
bounded away from the origin, even when the shell lies far in the exterior. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Annular
open CanonicalForm CapMetric Radial

def momentumN (t s b : ℝ) := Real.sqrt (b^2+t*cutoff (s*b))
def densitySlope (s b : ℝ) := s/(2*b)*deriv cutoff (s*b)
def densityN (t s b : ℝ) := 1+t*densitySlope s b
def increment (t s b : ℝ) := cutoff (s*b)/(momentumN t s b+b)

theorem momentum_posN {t b : ℝ} (ht : 0≤t) (hb : 0<b) (s : ℝ) : 0<momentumN t s b :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (mul_nonneg ht (cutoff_nonneg _)))

theorem momentum_error {t b : ℝ} (ht : 0≤t) (hb : 0<b) (s : ℝ) :
    momentumN t s b-b=t*increment t s b := by
  have hs : (momentumN t s b)^2=b^2+t*cutoff (s*b) :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg ht (cutoff_nonneg _)))
  unfold increment
  rw [←mul_div_assoc]
  apply (eq_div_iff (add_pos (momentum_posN ht hb s) hb).ne').mpr
  nlinarith

theorem rescale {r S : ℝ} (hr : 0<r) (hS : 0<S) (a b : ℝ) :
    momentum a S (r^2*b)=r^2*momentumN ((a/r)^4) (r^2/S) b ∧
    density a S (r^2*b)=densityN ((a/r)^4) (r^2/S) b := by
  have he : r^2*b/S=r^2/S*b := by ring
  constructor
  · apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).mp
    change (momentum a S (r^2*b))^2=(r^2*momentumN ((a/r)^4) (r^2/S) b)^2
    rw [momentum_sq,he,mul_pow (r^2) (momentumN _ _ _),momentumN,Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (cutoff_nonneg _)))]
    field_simp [hr.ne']
  · by_cases hb : b=0
    · simp [hb,density,densityN,densitySlope]
    · rw [density,he,densityN,densitySlope]
      field_simp [hb,hr.ne',hS.ne']

theorem momentum_flat {s b : ℝ} (hb : 0≤b) (hs : 2<s*b) (t : ℝ) :
    momentumN t s b=b ∧ densityN t s b=1 := by
  simp [momentumN,densityN,densitySlope,cutoff_outer hs.le,deriv_cutoff_outer hs,Real.sqrt_sq hb]

theorem bounded_parameter {b : ℝ} (hb : 1/4<b) (t s : ℝ) :
    momentumN t s b=momentumN t (min s 9) b ∧ densityN t s b=densityN t (min s 9) b := by
  by_cases hs : s≤9
  · simp [min_eq_left hs]
  · rw [min_eq_right (le_of_not_ge hs)]
    have hpos : 0≤b := by linarith
    have h9 : 2<9*b := by linarith
    have hfar := h9.trans_le (mul_le_mul_of_nonneg_right (le_of_not_ge hs) hpos)
    rw [(momentum_flat hpos hfar t).1,(momentum_flat hpos h9 t).1,
      (momentum_flat hpos hfar t).2,(momentum_flat hpos h9 t).2]
    exact ⟨rfl,rfl⟩

theorem density_window : ∃ t₀ : ℝ, 0<t₀ ∧ ∀ t∈Icc (0:ℝ) t₀, ∀ s∈Icc (0:ℝ) 9,
    ∀ b : ℝ, 1/4≤b → 1/2≤densityN t s b := by
  obtain ⟨M,hM,H⟩ := exists_derivative_bound
  have hpos : 0<1+36*M := by linarith
  refine ⟨1/(1+36*M),one_div_pos.mpr hpos,?_⟩
  intro t ht s hs b hb
  have hb' : 0<2*b := by linarith
  have hratio : 0≤s/(2*b) := div_nonneg hs.1 hb'.le
  have small : s/(2*b)≤18 := (div_le_iff₀ hb').mpr (by linarith [hs.2])
  have slope : |densitySlope s b|≤18*M := by
    rw [densitySlope,abs_mul,abs_of_nonneg hratio]
    exact mul_le_mul small (H _) (abs_nonneg _) (by norm_num)
  have ht' := (le_div_iff₀ hpos).mp ht.2
  have low := mul_le_mul_of_nonneg_left (abs_le.mp slope).1 ht.1
  unfold densityN
  nlinarith [ht.1]

theorem momentum_smoothAt {z : ℝ × ℝ × ℝ} (ht : 0≤z.1) (hb : 0<z.2.2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ × ℝ => momentumN w.1 w.2.1 w.2.2) z := by
  unfold momentumN
  apply ContDiffAt.sqrt
  · have hc := cutoff_smooth
    fun_prop
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (mul_nonneg ht (cutoff_nonneg _))).ne'

theorem slope_smoothAt {z : ℝ × ℝ} (hb : 0<z.2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => densitySlope w.1 w.2) z := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv cutoff) := ContDiff.deriv' (by simpa using cutoff_smooth)
  unfold densitySlope
  fun_prop (disch := positivity)

end Ricci5.Kummer.Annular
