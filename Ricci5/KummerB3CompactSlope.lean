import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Uniform control of secants in compact families of frames -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Projection
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {t : ℝ}
  {f v : ℝ → K → ℝ}

/-- First derivative continuous in both time and a compact parameter. -/
def CompactRate (f : ℝ → K → ℝ) (t : ℝ) :=
  ∃ v : ℝ → K → ℝ,
    (∀ᶠ s in 𝓝 t, ∀ y, HasDerivAt (fun r => f r y) (v s y) s) ∧
    ∀ y, ContinuousAt (Function.uncurry v) (t,y)

omit [CompactSpace K] in
theorem CompactRate.mul {g : ℝ → K → ℝ} (a : CompactRate f t) (b : CompactRate g t)
    (c : ∀ y, ContinuousAt (Function.uncurry f) (t,y))
    (d : ∀ y, ContinuousAt (Function.uncurry g) (t,y)) :
    CompactRate (fun r y => f r y*g r y) t := by
  obtain ⟨u,r,h⟩ := a
  obtain ⟨v,s,k⟩ := b
  exact ⟨fun z y => u z y*g z y + f z y*v z y,
    (r.and s).mono fun _ p y => (p.1 y).mul (p.2 y),
    fun y => ((h y).mul (d y)).add ((c y).mul (k y))⟩

omit [TopologicalSpace K] [CompactSpace K] in
private theorem secant {s : ℝ} (h : s ≠ t)
    (e : ∀ r ∈ uIcc t s, ∀ y, HasDerivAt (fun r => f r y) (v r y) r) (y : K) :
    ∃ z ∈ uIcc t s, slope (fun r => f r y) t s = v z y := by
  have m {a b : ℝ} (d : a < b) (j : uIcc t s = Icc a b) :
      ∃ z ∈ uIcc t s, slope (fun r => f r y) a b = v z y := by
    rw [j] at e ⊢
    obtain ⟨z,hz,k⟩ := exists_hasDerivAt_eq_slope (fun r => f r y) (fun r => v r y) d
      (fun x hx => (e x hx y).continuousAt.continuousWithinAt)
      (fun x hx => e x (Ioo_subset_Icc_self hx) y)
    exact ⟨z,Ioo_subset_Icc_self hz,by rwa [slope_def_field,eq_comm]⟩
  rcases lt_or_gt_of_ne h with d|d
  · rw [slope_comm]
    exact m d (uIcc_of_ge d.le)
  exact m d (uIcc_of_le d.le)

theorem CompactRate.secants (h : CompactRate f t) {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝[≠] t, ∀ a ∈ U, ∀ b ∈ U, ∀ y,
      |slope (fun r => f r y) t a - slope (fun r => f r y) t b| ≤ ε := by
  obtain ⟨w,e,d⟩ := h
  have u : ∀ᶠ r in 𝓝 t, ∀ y ∈ (univ : Set K), |w r y - w t y| < ε/2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    have c := ((d y).sub ((d y).comp (f:=fun p : ℝ × K => (t,p.2))
      (continuousAt_const.prodMk_nhds continuousAt_snd))).abs
    exact c (gt_mem_nhds (by simpa using (half_pos he)))
  obtain ⟨r,hr,m⟩ := Metric.eventually_nhds_iff.mp (e.and u)
  refine ⟨_,inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hr)) self_mem_nhdsWithin,?_⟩
  have approx (s : ℝ) (hs : s ∈ ball t r ∩ {t}ᶜ) (y) :
      |slope (fun r => f r y) t s - w t y| < ε/2 := by
    have k := (convex_ball t r).ordConnected.uIcc_subset (mem_ball_self hr) hs.1
    obtain ⟨z,hz,g⟩ := secant (v:=w) hs.2 (fun _ a => (m (k a)).1) y
    rw [g]
    exact (m (k hz)).2 y (mem_univ _)
  intro a ha b hb y
  exact (abs_sub_le _ (w t y) _).trans (by
    rw [abs_sub_comm (w t y)]
    linarith [approx a ha y,approx b hb y])
end Ricci5.Kummer.Projection
