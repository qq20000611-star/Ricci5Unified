import Ricci5.KummerA5Admissible
import Mathlib.Analysis.Calculus.Taylor

/-! # Detecting a nonzero jet by the one-sided Taylor quotient -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {c w : ℝ} {j : ℕ} {g : ℝ → ℝ}

theorem last_taylor (j : ℕ) (h : ∀ i < j, iteratedDeriv i g c = 0) (x : ℝ) :
    taylorWithinEval g j univ c x =
      ((j.factorial:ℝ)⁻¹ * (x-c)^j) * iteratedDeriv j g c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [taylorWithinEval_succ,ih (fun _ l => h _ (by omega)),h _ (Nat.lt_succ_self _),
      iteratedDerivWithin_univ,mul_zero,zero_add,smul_eq_mul,Nat.factorial_succ]
    push_cast; rfl

theorem zero_rpow {q : ℝ} (d : 0 < q) :
    Tendsto (fun x : ℝ => x^q) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow d.ne'] using!
    ((Real.continuous_rpow_const d.le).tendsto 0).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

theorem small_quotient {C : ℝ} (a : (j:ℝ) < w)
    (h : ∀ᶠ x in 𝓝[>] c, |g x| ≤ C * (x-c)^w) :
    Tendsto (fun x => ((x-c)^j)⁻¹ * g x) (𝓝[>] c) (𝓝 0) := by
  have d := sub_pos.mpr a
  have v : Tendsto (fun x => x-c) (𝓝[>] c) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using! (tendsto_id.mono_left (show 𝓝[>] c ≤ 𝓝 c from nhdsWithin_le_nhds)).sub_const c
    filter_upwards [self_mem_nhdsWithin] with x l using sub_pos.mpr (show c < x from l)
  have k : Tendsto (fun x => C * (x-c)^(w-j)) (𝓝[>] c) (𝓝 0) := by
    simpa using! (zero_rpow d |>.comp v).const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ k
  filter_upwards [h,self_mem_nhdsWithin] with x l m
  have x₁ := sub_pos.mpr (show c < x from m)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < ((x-c)^j)⁻¹),
    Real.rpow_sub_natCast x₁.ne',←div_eq_inv_mul,←mul_div_assoc]
  exact div_le_div_of_nonneg_right l (by positivity)

theorem zero_jet {C : ℝ} (a : (j:ℝ) < w) (s : ContDiff ℝ ∞ g)
    (h : ∀ᶠ x in 𝓝[>] c, |g x| ≤ C * (x-c)^w) : iteratedDeriv j g c = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have u : ∀ i < j, iteratedDeriv i g c = 0 :=
      fun i l => ih i l (lt_trans (by exact_mod_cast l) a)
    have k := taylor_tendsto (n:=j) convex_univ (mem_univ c)
      (s.of_le (by simp)).contDiffOn
    rw [nhdsWithin_univ] at k
    have l := (small_quotient a h).sub (k.mono_left nhdsWithin_le_nhds)
    rw [sub_zero] at l
    have p : Tendsto (fun _ : ℝ => (j.factorial:ℝ)⁻¹ * iteratedDeriv j g c)
        (𝓝[>] c) (𝓝 0) := by
      apply l.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have v := sub_pos.mpr (show c < x from hx)
      rw [smul_eq_mul,last_taylor j u]
      field_simp
      ring
    exact (mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds p)).resolve_left
      (by positivity)

end Ricci5.Kummer.Terminal
