import Ricci5.KummerA5Gaussian

/-! # Exact Gaussian mass, cutoff mass and positivity -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def edgeMass := ∫ t, edge t

theorem lag_integral {a : ℝ → ℝ} (h : Lag a) (t : ℝ) (G : ℝ → ℝ) :
    (∫ y : E, AxisHeat.heat a (t,y) * G (coord y 0)) =
      a t * ((∫ x, bell x * G (Real.sqrt t * x)) * fibreMass) := by
  by_cases v : 0 < t
  · simp only [heat_apply,mul_assoc,integral_const_mul]
    rw [marginal_time v]
  have z := h.outside t (fun e => v (window_pos e))
  simp [heat_apply,z]

theorem edge_integral (t : ℝ) :
    (∫ y : E, R (t,y)) = edge t * (Z * fibreMass) := by
  simpa only [R,bell_integral,mul_one] using! lag_integral edge_lag t (fun _ => 1)

theorem μ₀_eq : μ₀ = edgeMass * (Z * fibreMass) := by
  have a := bandR.rapid.integrable bandR.smooth.continuous.measurable
  rw [μ₀,Measure.volume_eq_prod ℝ E,integral_prod _ a]
  simp_rw [edge_integral]
  rw [integral_mul_const]; rfl

theorem edgeMass_pos : 0 < edgeMass := by
  have j := mass_pos
  rw [μ₀_eq] at j
  exact pos_of_mul_pos_left j (mul_nonneg Z_pos.le fibre_nn)

theorem fibre_pos : 0 < fibreMass := by
  have j := mass_pos
  rw [μ₀_eq] at j
  exact pos_of_mul_pos_right (pos_of_mul_pos_right j edgeMass_pos.le) Z_pos.le

theorem primitive_off {t : ℝ} (v : t ≤ 1) : primitive t = 0 := by
  unfold primitive
  rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ))]
  · simp
  intro y h; apply edge_zero; left
  rcases mem_uIcc.mp h with e|e <;> linarith [e.2]

theorem primitive_all {t : ℝ} (v : 3 ≤ t) : primitive t = edgeMass := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro y s
  have z := Function.mem_support.mp s
  constructor
  · by_contra! e; exact z (edge_zero (.inl (by linarith)))
  by_contra! e; exact z (edge_zero (.inr (by linarith)))

theorem cut_nn (t : ℝ) : 0 ≤ cut t := by
  by_cases q : 0 < t
  · have a := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (edge.continuous.intervalIntegrable (0:ℝ) t) (edge.continuous.intervalIntegrable t (4*t))
    have b := intervalIntegral.integral_nonneg (μ:=volume) (show t ≤ 4*t by linarith)
      (f:=⇑edge) (fun _ _ => edge.nonneg)
    unfold cut primitive
    linarith
  simp [cut,primitive_off (show 4*t ≤ 1 by linarith),primitive_off (show t ≤ 1 by linarith)]

end Ricci5.Kummer.Terminal
