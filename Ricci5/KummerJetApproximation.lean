import Ricci5.KummerJetCommutator
import Ricci5.KummerJetHolder
import Ricci5.KummerJetAverage
import Ricci5.KummerJetMollification

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Approximation in an interior ball. The a priori Hölder norm B can
be large. It enters neither the supremum nor the bound on the rows. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice
open MeasureTheory
set_option synthInstance.maxSize 4096
local instance approxJet1 : NormedAddCommGroup FullJet := inferInstance
local instance approxJet2 : NormedSpace ℝ FullJet := inferInstance
local instance approxJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance approxJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

variable {v : E → E} {o : E} {R s α B U J : ℝ}

set_option maxHeartbeats 1000000 in
theorem OnBall.approximate_rows (h : OnBall v o R α B)
    (hs : 0 < s) (hR : s < R) (hr : R ≤ 1) (ha : 0 < α) (hb : α < 1)
    (hu : ∀ x ∈ closedBall o R, ‖v x‖ ≤ U)
    {A : I → E → FullJet →L[ℝ] ℝ}
    (sm : ∀ j, ∀ x ∈ closedBall o R, ContDiffAt ℝ 1 (A j) x)
    (H : ∀ j, Box (closedBall o R) R α (fun x => A j x (fullJet v x)) J)
    (e : ℝ) (he : 0 < e) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : E → E, ContDiff ℝ (⊤ : ℕ∞) w ∧
      (∀ x ∈ closedBall o s, ‖w x‖ ≤ U) ∧
      (∀ j, Box (closedBall o s) s α (fun x => A j x (fullJet w x)) (J + e)) ∧
      ∀ x ∈ closedBall o s, ‖fullJet w x - fullJet v x‖ ≤ ε := by
  obtain ⟨M,hm,g0,g1⟩ := h.fullJet_holder ha hb (hs.trans hR) hr
  have hg := h.fullJet_continuous
  obtain ⟨d,hd,C⟩ := jet_commutator (Z:=FullJet) (g:=fullJet v) (A:=A)
    hs hR hr ha hb hm g0 g1 sm H e he
  have lim : Tendsto (fun t : ℝ => M * t ^ α) (𝓝[>] 0) (𝓝 0) := by
    have lt : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [Real.zero_rpow ha.ne',mul_zero] using
      (lt.rpow_const (p:=α) (Or.inr ha.le)).const_mul M
  have a0 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have a1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min d (R-s) :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min hd (sub_pos.mpr hR)))
  obtain ⟨σ,pos,lt,err⟩ := (a0.and (a1.and (lim.eventually_lt_const hε))).exists
  have sd : σ < d := (lt_min_iff.mp lt).1
  have small : s + σ < R := by linarith [(lt_min_iff.mp lt).2]
  let μ : Measure E := Measure.addHaar
  let b : ContDiffBump (0:E) := ⟨σ/2,σ,half_pos pos,half_lt_self pos⟩
  let k := b.normed μ
  have mass : (∫ t, k t ∂μ) = 1 := b.integral_normed
  have nn : ∀ t, 0 ≤ k t := b.nonneg_normed
  have sk : Function.support k ⊆ ball 0 σ := b.support_normed_eq.subset
  have hk : Continuous k := b.continuous_normed
  have hc : HasCompactSupport k := b.hasCompactSupport_normed
  obtain ⟨w,hw,jet⟩ := h.mollify_jet hs pos small μ (k:=k) b.contDiff_normed sk
  refine ⟨w,hw,?_,?_,?_⟩
  · intro x hx
    change ‖(fullJet w x).1‖ ≤ U
    rw [jet _ hx]
    exact jet_average_value μ (g:=fullJet v) hg hk hc sk nn mass small.le hu hx
  · intro j
    have T := C μ (k:=k) b.integrable_normed mass nn (sk.trans (ball_subset_ball sd.le))
      (fun x hx => jet_average_integrable μ (V:=FullJet) (g:=fullJet v) hg hk hc sk small.le hx) j
    refine ⟨T.nonneg,fun x hx => ?_,fun x hx y hy => ?_⟩
    · rw [jet _ hx]
      exact T.sup x hx
    · rw [jet _ hx,jet _ hy]
      exact T.osc x hx y hy
  · intro x hx
    rw [jet _ hx]
    exact (jet_average_error_norm μ (g:=fullJet v) hg hk hc sk nn mass small.le pos ha hm.le
      g1 hx).trans err.le

end Ricci5.Kummer.Schauder.SecondOrder
