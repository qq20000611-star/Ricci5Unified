import Ricci5.KummerPeriodRelabel

/-! One neighborhood works for the normalization and its inverse, including
all orders of differentiation. The parameter is signed, so both maps are
controlled by the same constants. -/
noncomputable section
open Matrix Filter Set Topology Metric
open scoped Matrix.Norms.Operator
namespace Ricci5.Kummer.PeriodChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
local notation "ω" => (⊤ : WithTop ℕ∞)

def Regular (x : ℝ × Labels) : Prop :=
  ContDiffAt ℝ ω remainder x ∧
  ContDiffAt ℝ ω (fun z : ℝ × Labels => changeLabels z.1 z.2) x ∧
  changeLabels (-x.1) (changeLabels x.1 x.2) = x.2 ∧
  frame (argument x) * (1 + argument x) * (frame (argument x))ᵀ = 1 ∧
  (changeLabels x.1 - id) =ᶠ[𝓝 x.2] x.1 • (fun q => remainder (x.1,q)) ∧
  ContDiffAt ℝ ω frame (argument x)

theorem regular_at_zero (q : Labels) : ∀ᶠ x in 𝓝 ((0:ℝ),q), Regular x := by
  have ht : Tendsto argument (𝓝 ((0:ℝ),q)) (𝓝 0) := by
    simpa [argument] using! (argument_smooth.continuous.tendsto (0,q))
  have nh : ∀ᶠ x in 𝓝 ((0:ℝ),q), ∀ᶠ z in 𝓝 x,
      frame (argument z) - 1 = argument z * factor (argument z) :=
    (ht.eventually frame_difference).eventually_nhds
  filter_upwards [ht.eventually (factor_smooth.eventually (by simp)),
    ht.eventually (frame_smooth.eventually (by simp)),ht.eventually frame_normalization,nh]
      with x h1 h2 h3 h4
  have sym : (argument x)ᵀ = argument x := by rw [argument,transpose_smul,scatter_symm]
  obtain ⟨_,he,hi⟩ := h3 sym
  have hs : ContDiffAt ℝ ω (fun z : ℝ × Labels => changeLabels z.1 z.2) x :=
    act_smooth.contDiffAt.comp x ((h2.comp x argument_smooth.contDiffAt).prodMk contDiffAt_snd)
  refine ⟨remainder_smooth h1,hs,signed_inverse hi,he,?_,h2⟩
  have t : Tendsto (fun y : Labels => (x.1,y)) (𝓝 x.2) (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [t.eventually h4] with y hy
  exact change_difference hy

theorem uniform_tube (C : ℝ) {P : ℝ × Labels → Prop}
    (hP : ∀ q : Labels, ∀ᶠ x in 𝓝 ((0:ℝ),q), P x) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → ∀ q : Labels, ‖q‖ ≤ C → P (t,q) := by
  let U := interior {x | P x}
  have inc : {(0:ℝ)} ×ˢ closedBall (0:Labels) C ⊆ U := by
    rintro ⟨t,q⟩ ⟨ht,_⟩
    obtain rfl : t = 0 := ht
    exact mem_interior_iff_mem_nhds.mpr (hP q)
  obtain ⟨u,v,hu,_,h0,hs,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall (0:Labels) C) isOpen_interior inc
  obtain ⟨r,rp,hr⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h0 (mem_singleton _)))
  refine ⟨r/2,half_pos rp,?_⟩
  intro t ht q hq
  have tu : t ∈ u := hr (mem_ball_zero_iff.mpr (by
    rw [Real.norm_eq_abs]
    exact ht.trans_lt (half_lt_self rp)))
  change (t,q) ∈ {x | P x}
  exact interior_subset (h (show (t,q) ∈ u ×ˢ v from ⟨tu,hs (mem_closedBall_zero_iff.mpr hq)⟩))

theorem uniform_neighborhood (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → ∀ q : Labels, ‖q‖ ≤ C → Regular (t,q) :=
  uniform_tube C regular_at_zero

end Ricci5.Kummer.PeriodChart
