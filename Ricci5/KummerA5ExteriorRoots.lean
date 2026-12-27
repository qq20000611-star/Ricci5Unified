import Ricci5.KummerA5Rolle

/-! # The two exterior Hermite roots via decay of the weighted polynomial -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {a x : ℝ} {n : ℕ}

theorem next_right (h : 0 < a) (e : H a n x = 0) :
    ∃ y, x < y ∧ H a (n+1) y = 0 := by
  have t : ∀ᶠ y in 𝓝[>] x, H a n y ≠ 0 :=
    ((H_deriv a n x).eventually_ne (simple_H h e)).filter_mono (nhdsGT_le_nhdsNE _)
  obtain ⟨y,l,k⟩ := (t.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have d : weightedH a n y ≠ 0 := mul_ne_zero l (Real.exp_ne_zero _)
  let g (u : ℝ) := weightedH a n y * weightedH a n u
  have j : 0 < g y := mul_self_pos.mpr d
  have v : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero] using! (weightedH_decay h n).const_mul (weightedH a n y)
  obtain ⟨w,b,c⟩ := ((eventually_gt_atTop y).and (v.eventually (gt_mem_nhds j))).exists
  have r : Continuous g := continuous_const.mul (weightedH_continuous h n)
  have u (z : ℝ) (i : z ∈ Icc x w \ Ioo x w) : g z < g y := by
    rcases i.1.1.eq_or_lt with m|m
    · rw [←m]; exact (show g x = 0 by simp [g,weightedH,e]).trans_lt j
    have s : z = w := i.1.2.eq_or_lt.resolve_right fun q => i.2 ⟨m,q⟩
    rwa [s]
  obtain ⟨z,w₁,w₂⟩ := isCompact_Icc.exists_isLocalMax_mem_open Ioo_subset_Icc_self
    r.continuousOn (show y ∈ Icc x w from ⟨(show x < y from k).le,b.le⟩) u isOpen_Ioo
  have f := w₂.hasDerivAt_eq_zero ((weightedH_deriv h n z).const_mul (weightedH a n y))
  exact ⟨z,w₁.1,(weightedH_root h _ _).mp ((mul_eq_zero.mp f).resolve_left d)⟩

theorem next_left (h : 0 < a) (e : H a n x = 0) :
    ∃ y, y < x ∧ H a (n+1) y = 0 := by
  obtain ⟨z,l,k⟩ := next_right (x:=-x) (n:=n) h (by rw [H_sign,e,mul_zero])
  exact ⟨-z,by linarith,by rw [H_sign,k,mul_zero]⟩

theorem next_nearest (h : 0 < a) (e : x ∈ rootsH a n) :
    ∃ z ∈ rootsH a (n+1), x < z ∧ ∀ y ∈ rootsH a n, x < y → z < y := by
  let T := (rootsH a (n+1)).filter (x < ·)
  obtain ⟨w,l,k⟩ := next_right h (mem_rootsH.mp e)
  have d : T.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨mem_rootsH.mpr k,l⟩⟩
  obtain ⟨u,v⟩ := Finset.mem_filter.mp (T.min'_mem d)
  refine ⟨_,u,v,?_⟩
  intro y m b
  obtain ⟨t,i,j⟩ := next_between h b (mem_rootsH.mp e) (mem_rootsH.mp m)
  exact (T.min'_le t (Finset.mem_filter.mpr ⟨mem_rootsH.mpr j,i.1⟩)).trans_lt i.2

end Ricci5.Kummer.Terminal
