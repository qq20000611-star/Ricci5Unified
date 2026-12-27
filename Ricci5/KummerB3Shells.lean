import Ricci5.Shells

/-!
# The transverse integration estimate in B3

The same central annuli are used for a value and for a difference quotient.
Only the constant part of the numerator loses a logarithm. In particular the
constant below is independent of the number of annuli and of the measure.
-/
noncomputable section
open Set Finset MeasureTheory Real
namespace Ricci5.Kummer.Projection

set_option maxHeartbeats 800000
variable {a δ D E P C : ℝ}

def annulus {X : Type*} (s : X → ℝ) (r : ℝ) := {x | r ≤ s x ∧ s x < 2*r}

structure Shells {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : X → ℝ)
    (a C : ℝ) : Prop where
  pos : 0 < a
  small : a ≤ 1
  nn : 0 ≤ C
  range : ∀ x, s x ∈ Icc a 1
  measurable : ∀ j : ℕ, MeasurableSet (annulus s (a*2^j))
  volume : ∀ j : ℕ, a*2^j ≤ 1 → μ.real (annulus s (a*2^j)) ≤ C*(a*2^j)^4

def density (a δ D E P r : ℝ) := (D + E*r + P*(a/r)^δ)/r^4

def budget (a D E P : ℝ) := D*(1+|log a|) + E + P

def shellConstant (δ : ℝ) := 4 + (log 2)⁻¹ + (1-(2:ℝ)^(-δ))⁻¹

theorem shellConstant_pos (hd : 0 < δ) : 0 < shellConstant δ := by
  have l := log_pos (show (1:ℝ) < 2 by norm_num)
  have b := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (show (1:ℝ) < 2 by norm_num)
    (neg_lt_zero.mpr hd))
  unfold shellConstant
  positivity

private def fee (a δ D E P : ℝ) (j : ℕ) :=
  D + E*(2*(a*2^j)) + P*((2:ℝ)^(-δ))^j

private theorem fee_nonneg (ha : 0 < a) (hD : 0 ≤ D) (hE : 0 ≤ E) (hP : 0 ≤ P)
    (j : ℕ) : 0 ≤ fee a δ D E P j := by unfold fee; positivity

private theorem on_shell (ha : 0 < a) (hd : 0 < δ)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hP : 0 ≤ P) {r : ℝ} {j : ℕ}
    (lo : a*2^j ≤ r) (hi : r < 2*(a*2^j)) :
    density a δ D E P r ≤ fee a δ D E P j / (a*2^j)^4 := by
  have pr : 0 < r := lt_of_lt_of_le (by positivity) lo
  have he : (a / (a * 2^j))^δ = ((2:ℝ)^(-δ))^j := by
    rw [show a/(a*2^j) = ((2:ℝ)^j)⁻¹ by field_simp, Real.inv_rpow (by positivity),
      ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (j:ℝ),
      rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      inv_pow]
  unfold density fee
  rw [← he]
  gcongr

private theorem count_bound (ha : 0 < a) {n : ℕ} (hn : a*2^n ≤ 1) :
    (n:ℝ)+1 ≤ (1 + (log 2)⁻¹)*(1+|log a|) := by
  have h := log_nonpos (by positivity) hn
  rw [log_mul ha.ne' (by positivity), log_pow] at h
  have ht := log_pos (show (1:ℝ) < 2 by norm_num)
  have hh : (n:ℝ) ≤ (log 2)⁻¹*|log a| := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ ht).mpr (by linarith [neg_le_abs (log a)])
  linarith [inv_pos.mpr ht, abs_nonneg (log a)]

private theorem sum_bound (ha : 0 < a) (hd : 0 < δ)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hP : 0 ≤ P) {n : ℕ} (hn : a*2^n ≤ 1) :
    (∑ j ∈ Finset.range (n+1), fee a δ D E P j) ≤ shellConstant δ * budget a D E P := by
  have ht := log_pos (show (1:ℝ) < 2 by norm_num)
  have hl := rpow_lt_one_of_one_lt_of_neg (show (1:ℝ) < 2 by norm_num) (neg_lt_zero.mpr hd)
  have hi := inv_pos.mpr (sub_pos.mpr hl)
  have hw : 4 ≤ shellConstant δ := by unfold shellConstant; linarith [inv_pos.mpr ht]
  have hx : 1+(log 2)⁻¹ ≤ shellConstant δ := by unfold shellConstant; linarith
  have hy : (1-(2:ℝ)^(-δ))⁻¹ ≤ shellConstant δ := by
    unfold shellConstant; linarith [inv_pos.mpr ht]
  have hg : ∑ j ∈ Finset.range (n+1), ((2:ℝ)^(-δ))^j ≤ (1-(2:ℝ)^(-δ))⁻¹ := by
    rw [geom_sum_eq hl.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)
  unfold fee
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, geom_sum_eq (by norm_num : (2:ℝ) ≠ 1), pow_succ]
  unfold budget
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [mul_comm (shellConstant δ), mul_assoc, mul_comm (1 + |log a|), mul_comm D]
    gcongr
    exact (count_bound ha hn).trans (by gcongr)
  · rw [mul_comm (shellConstant δ)]
    apply mul_le_mul_of_nonneg_left _ hE
    refine le_trans ?_ hw
    norm_num
    linarith
  · rw [mul_comm (shellConstant δ)]
    exact mul_le_mul_of_nonneg_left (hg.trans hy) hP

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {s : X → ℝ}

theorem Shells.integral (v : Shells μ s a C) (hd : 0 < δ)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hP : 0 ≤ P) {f : X → ℝ}
    (hf : ∀ x, |f x| ≤ density a δ D E P (s x)) :
    |∫ x, f x ∂μ| ≤ C * shellConstant δ * budget a D E P := by
  have ha := v.pos
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (one_le_div ha |>.mpr v.small)
    (by norm_num : (1:ℝ)<2)
  rw [le_div_iff₀' ha] at hn
  rw [div_lt_iff₀' ha] at hn'
  let B (j : ℕ) := annulus s (a*2^j)
  let U (j : ℕ) := fee a δ D E P j / (a*2^j)^4
  let F (j : ℕ) := (B j).indicator (fun _ => U j)
  have hi (j : ℕ) : Integrable (F j) μ :=
    (integrable_const _).indicator (v.measurable _)
  have hF (j : ℕ) (x) : 0 ≤ F j x :=
    indicator_nonneg (fun _ _ => div_nonneg (fee_nonneg ha hD hE hP _) (by positivity)) _
  have le (x : X) : ‖f x‖ ≤ ∑ j ∈ Finset.range (n+1), F j x := by
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (one_le_div ha |>.mpr (v.range x).1)
      (by norm_num : (1:ℝ)<2)
    rw [le_div_iff₀' ha] at hj
    rw [div_lt_iff₀' ha, pow_succ, ← mul_assoc, mul_comm _ (2:ℝ)] at hj'
    have jm : j ∈ Finset.range (n+1) := by
      rw [Finset.mem_range]
      by_contra! he
      have hle : a*2^(n+1) ≤ a*2^j := by gcongr; norm_num
      exact (not_lt_of_ge (hle.trans (hj.trans (v.range x).2))) hn'
    refine le_trans ?_ (single_le_sum (f := fun i => F i x) (fun i _ => hF i x) jm)
    rw [Real.norm_eq_abs, show F j x = U j from indicator_of_mem (show x ∈ B j from ⟨hj,hj'⟩) _]
    exact (hf x).trans (on_shell ha hd hD hE hP hj hj')
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans ?_
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => norm_nonneg (f x)))
    (integrable_finsetSum _ (fun j _ => hi j)) (Filter.Eventually.of_forall le)).trans ?_
  rw [integral_finsetSum _ (fun j _ => hi j), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_bound ha hd hD hE hP hn) v.nn)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have r : a*2^j ≤ 1 := le_trans (show a*2^j ≤ a*2^n by gcongr; norm_num) hn
  unfold F B
  rw [integral_indicator (v.measurable _), setIntegral_const, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (v.volume j r)
    (div_nonneg (fee_nonneg ha hD hE hP _) (by positivity))).trans ?_
  exact le_of_eq (by field_simp)

end Ricci5.Kummer.Projection
