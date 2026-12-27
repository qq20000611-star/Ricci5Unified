import Ricci5.CapCausalHolder

/-! Global invertibility on the genuine periodic multiplier Banach space
from a uniform local gain on data vanishing before the strip. -/
set_option maxHeartbeats 1200000
noncomputable section
open Set
namespace Ricci5.PeriodMoments.AxialHolder
variable {T L α h : ℝ}

def cut (hα : 0≤α) (hh : 0<h) (j : ℕ) (v : Space T L α) : Space T L α :=
  if j=0 then 0 else freeze hα (show 0≤(j:ℝ)*h by positivity) v

theorem cut_bound (hα : 0≤α) (hh : 0<h) (j : ℕ) (v : Space T L α) :
    ‖cut hα hh j v‖≤‖v‖ := by
  unfold cut
  split
  · rw [norm_zero]
    exact norm_nonneg _
  · exact freeze_bound _ _ _

theorem cut_cut (hα : 0≤α) (hh : 0<h) {i j : ℕ} (hij : i≤j) (v : Space T L α) :
    cut hα hh i (cut hα hh j v)=cut hα hh i v := by
  by_cases hi : i=0
  · simp [cut,hi]
  have hj : j≠0 := by omega
  simp only [cut,if_neg hi,if_neg hj]
  exact freeze_twice _ _ _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh.le) _

theorem cut_sub (hα : 0≤α) (hh : 0<h) (j : ℕ) (v w : Space T L α) :
    cut hα hh j (v-w)=cut hα hh j v-cut hα hh j w := by
  by_cases hj : j=0
  · simp [cut,hj]
  simp only [cut,if_neg hj,freeze_sub]

variable {K : Space T L α →L[ℝ] Space T L α}
theorem invertible (hT : 0<T) (hα : 0≤α) (hh : 0<h) (caus : Causal K)
    (gain : LocalGain K h) : IsUnit (1-K) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (T/h)
  have full := (div_lt_iff₀ hh).mp hm
  have ne : m≠0 := by
    rintro rfl
    simp at full
    linarith
  let p := fun j v => ‖cut hα hh j (v : Space T L α)‖
  let slabs : CausalSlabs K := by
    refine { count := m, p := p, first := ?_, last := ?_, le := cut_bound hα hh
             mono := ?_, add := ?_, sub := ?_, extend := ?_, local_gain := ?_ }
    · intro v
      simp only [p,cut,if_true,norm_zero]
    · intro v
      simp only [p,cut,if_neg ne,freeze_last hα _ full.le]
    · intro j v
      have b := cut_bound hα hh j (cut hα hh (j+1) v)
      rw [cut_cut _ _ (Nat.le_succ j)] at b
      exact b
    · intro j v w
      by_cases hj : j=0
      · simp only [p,cut,hj,if_true,norm_zero,add_zero,le_refl]
      simp only [p,cut,if_neg hj,freeze_add]
      exact norm_add_le _ _
    · intro j v w
      simp only [p,cut_sub]
      exact norm_sub_le _ _
    · intro j v
      refine ⟨cut hα hh j v,?_,le_rfl⟩
      simp only [p,cut_sub,cut_cut _ _ le_rfl,sub_self,norm_zero]
    · intro j v hv
      have old (pos : 0<(j:ℝ)*h) (x : Cylinder T) (hx : x.val.t≤(j:ℝ)*h) : value v x=0 := by
        have hj : j≠0 := by rintro rfl; simp at pos
        have z := norm_eq_zero.mp hv
        simp only [cut,if_neg hj] at z
        have b := congrArg (fun u => value u x) z
        simpa only [freeze_value,stop_fix _ _ hx] using! b
      have hprev : 0≤(j:ℝ)*h := by positivity
      have short := past_gain hα hh caus gain hT hprev v old
      simp only [p,cut,if_neg (Nat.succ_ne_zero j),Nat.cast_succ,add_mul,one_mul]
      exact short
  exact slabs.invertible

end Ricci5.PeriodMoments.AxialHolder
