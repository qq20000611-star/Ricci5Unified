import Ricci5.KummerTailC2

/-! Hölder estimates are only imposed in the interior of the prescribed
open set. No regularity at its boundary will be used. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.ChartCompactness
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => fderiv ℝ

variable {Ω : Set E} {u : ℕ → E → V} {v : E → V}
theorem open_equi_of_bound 
    (H : ∀ p ∈ Ω, ∃ r C : ℝ, 0<r ∧ ∀ᶠ n in atTop, ∀ y ∈ ball p r,
      DifferentiableAt ℝ (u n) y ∧ ‖D (u n) y‖ ≤ C) :
    TailEquicontinuous (fun n (x : Ω) => u n x) := by
  intro x ε he
  let p : E := x.val
  obtain ⟨r,C,hr,h⟩ := H p x.property
  have cont : Continuous (fun t : ℝ => C*t) := continuous_const.mul continuous_id
  obtain ⟨δ,hδ,hc⟩ := Metric.continuous_iff.mp cont 0 ε he
  refine ⟨min r δ,lt_min hr hδ,?_⟩
  filter_upwards [h] with n hn z hy
  let y : E := z.val
  change dist y p < min r δ at hy
  change dist (u n y) (u n p) < ε
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  have e := (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hn z hz).1) (fun z hz => (hn z hz).2) (mem_ball_self hr) (mem_ball.mpr hy₁)
  have hs := hc (dist y p) (by simpa using! hy₂)
  rw [Real.dist_eq,mul_zero,sub_zero,dist_eq_norm] at hs
  rw [dist_eq_norm]
  exact e.trans_lt ((le_abs_self _).trans_lt hs)

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem open_equi_of_holder 
    (H : ∀ p ∈ Ω, ∃ r C α : ℝ, 0<r ∧ 0<α ∧ ∀ᶠ n in atTop, ∀ y ∈ ball p r,
      dist (u n y) (u n p) ≤ C * dist y p ^ α) :
    TailEquicontinuous (fun n (x : Ω) => u n x) := by
  intro x ε he
  let p : E := x.val
  obtain ⟨r,C,α,hr,ha,h⟩ := H p x.property
  have cont : Continuous (fun t : ℝ => C*t^α) :=
    continuous_const.mul (Real.continuous_rpow_const ha.le)
  obtain ⟨δ,hδ,hc⟩ := Metric.continuous_iff.mp cont 0 ε he
  refine ⟨min r δ,lt_min hr hδ,?_⟩
  filter_upwards [h] with n hn z hy
  let y : E := z.val
  change dist y p < min r δ at hy
  change dist (u n y) (u n p) < ε
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  have hs := hc (dist y p) (by simpa using! hy₂)
  rw [Real.dist_eq,Real.zero_rpow ha.ne',mul_zero,sub_zero] at hs
  exact (hn y (mem_ball.mpr hy₁)).trans_lt ((le_abs_self _).trans_lt hs)


def OpenC2Bounds (Ω : Set E) (u : ℕ → E → V) : Prop :=
  ∀ p ∈ Ω, ∃ r C α : ℝ, 0<r ∧ 0<α ∧ ∀ᶠ n in atTop,
    ‖u n p‖ ≤ C ∧ ∀ y ∈ ball p r,
      ContDiffAt ℝ 2 (u n) y ∧ ‖D (u n) y‖ ≤ C ∧ ‖D (D (u n)) y‖ ≤ C ∧
      dist (D (D (u n)) y) (D (D (u n)) p) ≤ C * dist y p ^ α

namespace OpenC2Bounds


theorem subseq (h : OpenC2Bounds Ω u) {φ : ℕ → ℕ} (hm : StrictMono φ) :
    OpenC2Bounds Ω (u ∘ φ) := by
  intro p hp
  obtain ⟨r,C,α,hr,ha,H⟩ := h p hp
  exact ⟨r,C,α,hr,ha,hm.tendsto_atTop.eventually H⟩

theorem differentiable (h : OpenC2Bounds Ω u) : ∀ p ∈ Ω, ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ y ∈ ball p r, DifferentiableAt ℝ (u n) y := by
  intro p hp
  obtain ⟨r,C,α,hr,ha,H⟩ := h p hp
  exact ⟨r,hr,H.mono fun _ hn y hy => (hn.2 y hy).1.differentiableAt (by norm_num)⟩

theorem differentiable_deriv (h : OpenC2Bounds Ω u) : ∀ p ∈ Ω, ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ y ∈ ball p r, DifferentiableAt ℝ (D (u n)) y := by
  intro p hp
  obtain ⟨r,C,α,hr,ha,H⟩ := h p hp
  exact ⟨r,hr,H.mono fun _ hn y hy =>
    ((hn.2 y hy).1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)⟩

theorem equi (h : OpenC2Bounds Ω u) : TailEquicontinuous (fun n (x : Ω) => u n x) := by
  apply open_equi_of_bound
  intro p hp
  obtain ⟨r,C,α,hr,ha,H⟩ := h p hp
  exact ⟨r,C,hr,H.mono fun _ hn y hy =>
    ⟨(hn.2 y hy).1.differentiableAt (by norm_num),(hn.2 y hy).2.1⟩⟩

theorem equi_deriv (h : OpenC2Bounds Ω u) :
    TailEquicontinuous (fun n (x : Ω) => D (u n) x) := by
  apply open_equi_of_bound
  intro p hp
  obtain ⟨r,C,α,hr,ha,H⟩ := h p hp
  exact ⟨r,C,hr,H.mono fun _ hn y hy =>
    ⟨((hn.2 y hy).1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num),
      (hn.2 y hy).2.2.1⟩⟩

theorem equi_second (h : OpenC2Bounds Ω u) :
    TailEquicontinuous (fun n (x : Ω) => D (D (u n)) x) := by
  apply open_equi_of_holder
  intro p hp
  obtain ⟨r,C,α,hr,ha,H⟩ := h p hp
  exact ⟨r,C,α,hr,ha,H.mono fun _ hn y hy => (hn.2 y hy).2.2.2⟩

theorem regular_along (h : OpenC2Bounds Ω u) {x : ℕ → E} {p : E}
    (hp : p ∈ Ω) (hx : Tendsto x atTop (𝓝 p)) :
    ∀ᶠ n in atTop, ContDiffAt ℝ 2 (u n) (x n) := by
  obtain ⟨r,C,α,hr,ha,H⟩ := h p hp
  filter_upwards [H, hx.eventually (ball_mem_nhds p hr)] with n hn hx'
  exact (hn.2 _ hx').1

end OpenC2Bounds

end Ricci5.Kummer.ChartCompactness
