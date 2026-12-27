import Ricci5.CapMomentLimits

/-! The shell criterion for the geometric adjoint defect in the cap inverse proof. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Topology
namespace Ricci5.CapMoments

def normalizedDefect (σ a : ℝ) (j : ℕ) (d : ℝ) : ℝ :=
  a^2 * (a/(a*2^j))^σ * (a*2^j)^4 * d

private theorem weight_ratio {a : ℝ} (ha : 0 < a) (σ : ℝ) (j : ℕ) :
    (a/(a*2^j))^σ = ratio σ^j := by
  have e : a/(a*2^j) = ((2:ℝ)^j)⁻¹ := by field_simp [ha.ne']
  rw [e, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ratio,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rw [mul_comm (j:ℝ)]

theorem defect_rescaling {a : ℝ} (ha : 0<a) (σ : ℝ) (j : ℕ) (d : ℝ) :
    normalizedDefect σ a j d = (ratio σ^j*((2:ℝ)^j)^4)*(a^6*d) := by
  rw [normalizedDefect,weight_ratio ha]
  ring

theorem defect_domination {a C d : ℝ} (ha : 0<a) (σ : ℝ) (j : ℕ)
    (hn : 0 ≤ d) (hd : d ≤ C/(a*2^j)^6) :
    ‖normalizedDefect σ a j d‖ ≤ C*(ratio σ/4)^j := by
  have hr := (ratio_pos σ).le
  have hp : (4:ℝ)^j = ((2:ℝ)^j)^2 := by
    calc (4:ℝ)^j = ((2:ℝ)^2)^j := by norm_num
         _ = _ := pow_right_comm _ _ _
  rw [defect_rescaling ha,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (ratio σ^j*((2:ℝ)^j)^4)*(a^6*(C/(a*2^j)^6)) := by gcongr
    _ = _ := by rw [div_pow,hp]; field_simp [ha.ne']

theorem defect_tail {a C σ : ℝ} (ha : 0<a) (hσ : 0<σ) (d : ℕ → ℝ)
    (hd : ∀ j, 0 ≤ d j ∧ d j ≤ C/(a*2^j)^6) (N : ℕ) :
    (∑' k, ‖normalizedDefect σ a (N+k) (d (N+k))‖) ≤ C*(ratio σ/4)^N/(1-ratio σ/4) := by
  have hr := (ratio_pos σ).le
  have hlt : ratio σ/4 < 1 := by linarith [ratio_lt_one hσ]
  have geo := hasSum_geometric_of_lt_one (by positivity : 0 ≤ ratio σ/4) hlt
  have hmaj : HasSum (fun k : ℕ => C*(ratio σ/4)^(N+k)) (C*(ratio σ/4)^N/(1-ratio σ/4)) := by
    simpa only [pow_add,← mul_assoc,div_eq_mul_inv] using! geo.mul_left (C*(ratio σ/4)^N)
  have bound (k : ℕ) := defect_domination ha σ (N+k) (hd _).1 (hd _).2
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) bound hmaj.summable
  exact hasSum_le bound hs.hasSum hmaj

/-- Fixed-scale smallness plus b⁻⁶ control on every shell makes the full
dimensionless defect small. The local rate may depend on the shell. -/
theorem defect_tendsto_zero {a : ℕ → ℝ} (ha : ∀ n, 0<a n) {σ C : ℝ} (hσ : 0<σ) (d : ℕ → ℕ → ℝ)
    (hd : ∀ n j, 0 ≤ d n j ∧ d n j ≤ C/(a n*2^j)^6)
    (hlocal : ∀ j, Tendsto (fun n => a n^6*d n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' j, normalizedDefect σ (a n) j (d n j)) atTop (𝓝 0) := by
  have hr := (ratio_pos σ).le
  have hlt : ratio σ/4 < 1 := by linarith [ratio_lt_one hσ]
  have hsum := (summable_geometric_of_lt_one (by positivity : 0 ≤ ratio σ/4) hlt).mul_left C
  have each (j : ℕ) : Tendsto (fun n => normalizedDefect σ (a n) j (d n j)) atTop (𝓝 0) := by
    simpa only [fun n => defect_rescaling (ha n), mul_zero] using!
      (hlocal j).const_mul (ratio σ^j*((2:ℝ)^j)^4)
  have h := tendsto_tsum_of_dominated_convergence hsum each (.of_forall fun n j =>
    defect_domination (ha n) σ j (hd n j).1 (hd n j).2)
  simpa using! h
end Ricci5.CapMoments
