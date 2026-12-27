import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic

/-! A smooth parameter on the entire real time axis that stays in a
given open interval and agrees with genuine translated time near zero. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
namespace Ricci5.Analysis

theorem smooth_local_time {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ t, u t∈Ioo a b) ∧ u =ᶠ[𝓝 0] fun t => t₀+t := by
  let d := min (t₀-a) (b-t₀)
  have hd : 0<d := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  let φ : ContDiffBump (0:ℝ) := ⟨d/4,d/2,by positivity,by linarith⟩
  let u := fun t : ℝ => t₀+φ t*t
  refine ⟨u,contDiff_const.add (φ.contDiff.mul contDiff_id),fun t => ?_,?_⟩
  · by_cases hz : φ t=0
    · simpa [u,hz] using ht
    · have hs : t∈Function.support φ := hz
      rw [φ.support_eq] at hs
      have hab : |t|<d/2 := by simpa [Real.dist_eq,φ] using mem_ball.mp hs
      have bd : |φ t*t|≤|t| := by
        rw [abs_mul,abs_of_nonneg φ.nonneg]
        exact mul_le_of_le_one_left (abs_nonneg _) φ.le_one
      have upper := le_abs_self (φ t*t)
      have lower := neg_abs_le (φ t*t)
      have dl : d≤t₀-a := min_le_left _ _
      have dr : d≤b-t₀ := min_le_right _ _
      exact ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
  · filter_upwards [φ.eventuallyEq_one] with t ht
    change φ t=1 at ht
    simp [u,ht]

theorem smooth_slab_time {a b t₀ T : ℝ} (h0 : a<t₀) (hT : 0≤T) (hend : t₀+T<b) :
    ∃ (d : ℝ) (u : ℝ → ℝ), 0<d ∧ ContDiff ℝ ∞ u ∧
      (∀ t, u t∈Ioo a b) ∧ ∀ t∈Ioo (-d) (T+d), u t=t₀+t := by
  let δ := min (t₀-a) (b-(t₀+T))
  have hd : 0<δ := lt_min (sub_pos.mpr h0) (sub_pos.mpr hend)
  have dl : δ≤t₀-a := min_le_left _ _
  have dr : δ≤b-(t₀+T) := min_le_right _ _
  let φ : ContDiffBump (T/2) := ⟨T/2+δ/3,T/2+2*δ/3,by linarith,by linarith⟩
  let u := fun t : ℝ => (t₀+T/2)+φ t*(t-T/2)
  refine ⟨δ/3,u,by positivity,contDiff_const.add (φ.contDiff.mul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro t
    by_cases hz : φ t=0
    · simp only [u,hz,zero_mul,add_zero,Set.mem_Ioo]; constructor <;> linarith
    · have hs : t∈Function.support φ := hz
      rw [φ.support_eq] at hs
      have hab : |t-T/2|<T/2+2*δ/3 := by simpa [Real.dist_eq,φ] using mem_ball.mp hs
      have bd : |φ t*(t-T/2)|≤|t-T/2| := by
        rw [abs_mul,abs_of_nonneg φ.nonneg]
        exact mul_le_of_le_one_left (abs_nonneg _) φ.le_one
      have up := le_abs_self (φ t*(t-T/2))
      have low := neg_abs_le (φ t*(t-T/2))
      exact ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
  · intro t ht
    obtain ⟨lo,hi⟩ := ht
    have atOne : φ t=1 := φ.one_of_mem_closedBall (by
      rw [mem_closedBall,Real.dist_eq,abs_le]
      change -(T/2+δ/3)≤t-T/2 ∧ t-T/2≤T/2+δ/3
      constructor <;> linarith)
    dsimp [u]; rw [atOne,one_mul]; ring

end Ricci5.Analysis
