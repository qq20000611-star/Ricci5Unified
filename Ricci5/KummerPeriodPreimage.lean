import Ricci5.KummerPeriodJets

/-! Solve for input labels within the original chart on a uniform smaller ball. -/
noncomputable section
open Matrix Filter Set Topology Metric
open scoped Matrix.Norms.Operator
namespace Ricci5.Kummer.PeriodChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
local notation "ω" => (⊤ : WithTop ℕ∞)

def preimageShift (a : ℝ) (p u : Labels) := changeLabels (a^4) (p+u) - p
def normalizer (a : ℝ) (q : Labels) := frame ((-(a^4)) • scatter q)

theorem shift_identity (a : ℝ) (p u : Labels) :
    p + preimageShift a p u = changeLabels (a^4) (p+u) := add_sub_cancel _ _

theorem shifts {C d : ℝ} (hd : 0 < d) :
    ∃ (ε : ℝ) (K : ℕ → ℝ), 0 < ε ∧ (∀ n, 0 < K n) ∧
    ∀ a ∈ Ioo (0:ℝ) ε, ∀ p : Labels, ‖p‖ ≤ C → ∀ u ∈ ball (0:Labels) (d/2),
      let v := preimageShift a p u
      v ∈ ball (0:Labels) d ∧
      ContDiffAt ℝ ω (preimageShift a p) u ∧
      ContDiffAt ℝ ω (fun z => normalizer a (p + preimageShift a p z)) u ∧
      changeLabels (-(a^4)) (p+v) = p+u ∧
      Regular (-(a^4),p+v) ∧
      (∀ w ∈ ball (0:Labels) d, changeLabels (-(a^4)) (p+w) = p+u → w = v) ∧
      ∀ n, ‖iteratedFDeriv ℝ n (preimageShift a p - id) u‖ ≤ K n * a^4 := by
  obtain ⟨r,K,rp,kp,get⟩ := uniform_jets (C+d)
  have small : ∀ᶠ a : ℝ in 𝓝 0, a^4 < r ∧ K 0 * a^4 < d/2 := by
    exact ((continuous_id.pow 4).continuousAt.eventually_lt continuousAt_const
      (by simpa using rp)).and ((continuous_const.mul (continuous_id.pow 4)).continuousAt.eventually_lt
        continuousAt_const (by simpa using half_pos hd))
  obtain ⟨ε,ep,inc⟩ := Metric.mem_nhds_iff.mp small
  refine ⟨ε,K,ep,kp,?_⟩
  intro a ha p hp u hu
  obtain ⟨ar,ak⟩ := inc (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos ha.1]; exact ha.2))
  have ap : |a^4| = a^4 := abs_of_nonneg (by positivity)
  have key (z : Labels) (hz : z ∈ ball (0:Labels) d) : ‖p+z‖ ≤ C+d :=
    (norm_add_le _ _).trans (add_le_add hp (mem_ball_zero_iff.mp hz).le)
  have neg (z : Labels) (hz : z ∈ ball (0:Labels) d) :=
    (get (-(a^4)) (by rw [abs_neg,ap]; exact ar.le) _ (key z hz)).1
  obtain ⟨reg,bound⟩ := get (a^4) (ap.trans_le ar.le) _
    (key u (ball_subset_ball (half_lt_self hd).le hu))
  let v := preimageShift a p u
  have e : (preimageShift a p - id) = fun z => (changeLabels (a^4) - (id : Labels → Labels)) (p+z) := by
    funext z
    simp only [Pi.sub_apply,preimageShift,id_eq]
    abel
  have b (n : ℕ) : ‖iteratedFDeriv ℝ n (preimageShift a p - id) u‖ ≤ K n * a^4 := by
    rw [e,iteratedFDeriv_comp_add_left]
    simpa only [ap] using bound n
  have bl : ‖v-u‖ ≤ K 0 * a^4 := by simpa [v] using b 0
  have hv : v ∈ ball (0:Labels) d := by
    rw [mem_ball_zero_iff]
    have h := norm_add_le (v-u) u
    rw [sub_add_cancel] at h
    linarith [mem_ball_zero_iff.mp hu]
  have sm : ContDiffAt ℝ ω (preimageShift a p) u :=
    (reg.2.1.comp u (contDiffAt_const.prodMk (contDiffAt_const.add contDiffAt_id))).sub contDiffAt_const
  have back := neg v hv
  refine ⟨hv,sm,?_,?_,back,?_,b⟩
  · have H : ContDiffAt ℝ ω frame (argument (-(a^4),p+v)) := back.2.2.2.2.2
    exact H.comp u (argument_smooth.contDiffAt.comp u
      (contDiffAt_const.prodMk (contDiffAt_const.add sm)))
  · rw [shift_identity]
    exact reg.2.2.1
  · intro w hw he
    have idw := (neg w hw).2.2.1
    simp only [neg_neg,he] at idw
    exact add_left_cancel (idw.symm.trans (shift_identity a p u).symm)

end Ricci5.Kummer.PeriodChart
