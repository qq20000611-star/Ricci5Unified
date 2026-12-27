import Ricci5.EguchiHansonCutMode

/-! Uniform R⁻² bound for the coefficient of the uncut radial mode.
The estimate uses only the first two derivatives of one fixed smooth
cutoff, without a constant depending on the cap scale. -/
noncomputable section
open Matrix Set Filter Topology Function
namespace Ricci5.EguchiHanson.AngularForms.RadialTest
open PeriodForm LocalMetric
variable {a r : ℝ} {x : Space4} {f f' : ℝ → ℝ} {u : ℝ}

open Ricci5.Kummer.Radial
variable {R M : ℝ}

theorem off (hR : 0<R) (h : r∉Icc (R/2) R) : errorFactor a R r=0 := by
  have p : 2*r/R<1 ∨ 2<2*r/R := by
    simp only [mem_Icc,not_and_or,not_le] at h
    rw [div_lt_one hR,lt_div_iff₀ hR]
    rcases h with h|h <;> [left;right] <;> linarith
  rw [errorFactor,cutDD,cutD,(derivatives_off p).1,(derivatives_off p).2]
  ring

theorem estimate (ha : 0<a) (hr : a<r) (hR : 0<R) (hM : 0≤M)
    (b : ∀ t, |deriv cutoff t|≤M ∧ |deriv (deriv cutoff) t|≤M) :
    |errorFactor a R r|≤24*M/R^2 := by
  by_cases h : r∈Icc (R/2) R
  · have p := ha.trans hr
    have l : (a/r)^4≤1 := pow_le_one₀ (by positivity) ((div_le_one p).mpr hr.le)
    have g := show 0≤(a/r)^4 by positivity
    have k : |1-(a/r)^4|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have j : |9*(a/r)^4-5|≤5 := abs_le.mpr ⟨by linarith,by linarith⟩
    have s : 0<2/R := by positivity
    have q := mul_le_mul k (mul_le_mul_of_nonneg_right (b (2*r/R)).2 (sq_nonneg (2/R)))
      (by positivity) (by norm_num)
    have z := mul_le_mul j (mul_le_mul_of_nonneg_right (b (2*r/R)).1 s.le)
      (by positivity) (by norm_num)
    unfold errorFactor cutD cutDD
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_div,abs_of_pos p,abs_of_pos hR,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg (2/R))]
    have u := div_le_div₀ (by positivity : (0:ℝ)≤5*(M*(2/R))) z (by positivity : 0<R/2) h.1
    apply (add_le_add q u).trans_eq
    field_simp
    <;> ring
  · rw [off hR h,abs_zero]
    positivity

theorem uniform : ∃ C : ℝ, 0≤C ∧
    ∀ (a R r : ℝ), 0<a → a<r → 0<R → |errorFactor a R r|≤C/R^2 := by
  obtain ⟨M,m,b⟩ := derivatives_bounded
  exact ⟨24*M,by positivity,fun _ _ _ ha hr hR => estimate ha hr hR m b⟩

end Ricci5.EguchiHanson.AngularForms.RadialTest
