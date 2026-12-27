import Ricci5.KummerLinkBase

/-! Sharp polar integral bound for each integer pair. A finite sum and passage to a scalar limit preserve its constant. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


theorem mode_bound (b : Data) (m n : ℤ) (hf : Finite b m n) :
    |∫ x in polar, hel b m n x| ≤ ∫ x in polar, eng b m n x := by
  by_cases hn : n = 0
  · subst n
    simp only [Int.cast_zero] at hf ⊢
    refine abs_le.mpr ⟨lower_integral b m hf, ?_⟩
    by_cases hm : m = 0
    · subst m
      simp only [Int.cast_zero] at hf ⊢
      exact invariant_integral b hf
    · have h : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      exact upper_integral b m hf (by nlinarith [sq_abs (m : ℝ)])
  · have h : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    exact (le_mul_of_one_le_left (abs_nonneg _) h).trans (fibre_integral b m n hf)

structure Wave where
  b : Data
  m : ℤ
  n : ℤ
  phase : ℝ
  finite : Finite b m n

def weight (w : Wave) := if w.m = 0 ∧ w.n = 0 then (2*π)^2 else (2*π)^2/2

def signed (w : Wave) := weight w * ∫ x in polar, hel w.b w.m w.n x
def cost (w : Wave) := weight w * ∫ x in polar, eng w.b w.m w.n x

theorem sum_bound {ι : Type*} (s : Finset ι) (w : ι → Wave) :
    |∑ i ∈ s, signed (w i)| ≤ ∑ i ∈ s, cost (w i) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have h : 0 ≤ weight (w i) := by unfold weight; split <;> positivity
  unfold signed cost
  rw [abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (mode_bound _ _ _ (w i).finite) h

theorem limit_bound {ι : Type*} (s : ℕ → Finset ι) (w : ℕ → ι → Wave)
    {h e : ℝ} (hh : Tendsto (fun k => ∑ i ∈ s k, signed (w k i)) atTop (𝓝 h))
    (he : Tendsto (fun k => ∑ i ∈ s k, cost (w k i)) atTop (𝓝 e)) :
    |h| ≤ e := le_of_tendsto_of_tendsto' hh.abs he (fun k => sum_bound (s k) (w k))


end Ricci5.EguchiHanson.Link.Mode
