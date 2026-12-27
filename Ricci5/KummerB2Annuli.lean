import Ricci5.KummerB3Shells
import Ricci5.KummerB2Radii

/-! # Uniform integration of subcritical inverse powers in dimension four -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

open Finset MeasureTheory Real
open Projection (annulus)
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
  {s : Y → ℝ} {r T C δ K : ℝ}

def geometricBudget (T δ : ℝ) := (2*T)^δ / ((2:ℝ)^δ-1)

theorem budget_pos (t : 0 < T) (h : 0 < δ) : 0 < geometricBudget T δ :=
  div_pos (Real.rpow_pos_of_pos (by positivity) _)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) h))

theorem dyadic_sum (p : 0 < r) (h : 0 < δ) {n : ℕ} (b : r*2^n ≤ T) :
    ∑ j ∈ Finset.range (n+1), (r*2^j)^δ ≤ geometricBudget T δ := by
  have e (j : ℕ) : (r*2^j)^δ = r^δ*((2:ℝ)^δ)^j := by
    rw [Real.mul_rpow p.le (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (j:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  have a := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) h
  simp_rw [e]
  rw [← Finset.mul_sum,geom_sum_eq a.ne',← mul_div_assoc,mul_sub,mul_one,← e]
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ (by positivity)).trans (Real.rpow_le_rpow (by positivity)
      (by rw [pow_succ,← mul_assoc,mul_comm _ (2:ℝ)]; gcongr) h.le)) (sub_nonneg.mpr a.le)

structure Annuli {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (s : Y → ℝ)
    (r T C : ℝ) : Prop where
  pos : 0 < r
  fit : r ≤ T
  nn : 0 ≤ C
  range : ∀ x, s x ∈ Icc r T
  measurable : ∀ j : ℕ, MeasurableSet (annulus s (r*2^j))
  volume : ∀ j : ℕ, r*2^j ≤ T → μ.real (annulus s (r*2^j)) ≤ C*(r*2^j)^4

set_option maxHeartbeats 800000 in
theorem Annuli.integral (v : Annuli μ s r T C) (hd : 0 ≤ δ) (hi : δ < 4) (k : 0 ≤ K)
    {f : Y → ℝ} (hf : ∀ x, |f x| ≤ K / (s x)^δ) :
    |∫ x, f x ∂μ| ≤ C*K*geometricBudget T (4-δ) := by
  have p := v.pos
  obtain ⟨n,hn,ht⟩ := exists_nat_pow_near (one_le_div p |>.mpr v.fit)
    (by norm_num : (1:ℝ)<2)
  rw [le_div_iff₀' p] at hn
  rw [div_lt_iff₀' p] at ht
  let B (j : ℕ) := annulus s (r*2^j)
  let F (j : ℕ) := (B j).indicator (fun _ => K/(r*2^j)^δ)
  have integr (j : ℕ) : Integrable (F j) μ := (integrable_const _).indicator (v.measurable j)
  have pos (x : Y) (j : ℕ) : 0 ≤ F j x :=
    indicator_nonneg (fun _ _ => by positivity) _
  have le (x : Y) : ‖f x‖ ≤ ∑ j ∈ Finset.range (n+1), F j x := by
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (one_le_div p |>.mpr (v.range x).1)
      (by norm_num : (1:ℝ)<2)
    rw [le_div_iff₀' p] at hj
    rw [div_lt_iff₀' p,pow_succ,← mul_assoc,mul_comm _ (2:ℝ)] at hj'
    have jm : j ∈ Finset.range (n+1) := by
      rw [Finset.mem_range]
      by_contra! e
      have hle : r*2^(n+1) ≤ r*2^j := by gcongr; norm_num
      exact (not_lt_of_ge (hle.trans (hj.trans (v.range x).2))) ht
    refine le_trans ?_ (single_le_sum (f:=fun i => F i x) (fun i _ => pos x i) jm)
    rw [Real.norm_eq_abs,show F j x = K/(r*2^j)^δ from
      indicator_of_mem (show x ∈ B j from ⟨hj,hj'⟩) _]
    exact (hf x).trans (div_le_div_of_nonneg_left k (by positivity)
      (Real.rpow_le_rpow (by positivity) hj hd))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg (f x))
    (integrable_finsetSum _ fun j _ => integr j) (Eventually.of_forall le)).trans ?_
  rw [integral_finsetSum _ fun j _ => integr j]
  apply le_trans _ (mul_le_mul_of_nonneg_left (dyadic_sum p (sub_pos.mpr hi) hn)
    (mul_nonneg v.nn k))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have bd : r*2^j ≤ T := le_trans (show r*2^j ≤ r*2^n by gcongr; norm_num) hn
  unfold F B
  rw [integral_indicator (v.measurable _),setIntegral_const,smul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (v.volume j bd) (by positivity))
  rw [Real.rpow_sub (by positivity),Real.rpow_ofNat]
  exact le_of_eq (by ring)

end Ricci5.Kummer.AxialGauge
