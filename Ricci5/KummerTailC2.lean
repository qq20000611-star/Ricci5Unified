import Mathlib.Analysis.Calculus.ContDiff.Comp
import Ricci5.KummerTailDeriv

/-! Local estimates yielding compactness of two-jets. Only the
second derivative needs a Hölder modulus. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.ChartCompactness
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => fderiv ℝ


def TailC2Bounds (u : ℕ → E → V) : Prop :=
  ∀ p, ∃ r C α : ℝ, 0<r ∧ 0<α ∧ ∀ᶠ n in atTop,
    ‖u n p‖ ≤ C ∧ ∀ y ∈ ball p r,
      ContDiffAt ℝ 2 (u n) y ∧ ‖D (u n) y‖ ≤ C ∧ ‖D (D (u n)) y‖ ≤ C ∧
      dist (D (D (u n)) y) (D (D (u n)) p) ≤ C * dist y p ^ α

namespace TailC2Bounds
variable {u : ℕ → E → V}

theorem subseq (h : TailC2Bounds u) {φ : ℕ → ℕ} (hm : StrictMono φ) :
    TailC2Bounds (u ∘ φ) := by
  intro p
  obtain ⟨r,C,α,hr,ha,H⟩ := h p
  exact ⟨r,C,α,hr,ha,hm.tendsto_atTop.eventually H⟩

theorem differentiable (h : TailC2Bounds u) : TailDifferentiable u := by
  intro p
  obtain ⟨r,C,α,hr,ha,H⟩ := h p
  exact ⟨r,hr,H.mono fun _ hn y hy => (hn.2 y hy).1.differentiableAt (by norm_num)⟩

theorem differentiable_deriv (h : TailC2Bounds u) : TailDifferentiable (fun n => D (u n)) := by
  intro p
  obtain ⟨r,C,α,hr,ha,H⟩ := h p
  exact ⟨r,hr,H.mono fun _ hn y hy =>
    ((hn.2 y hy).1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)⟩

theorem equi (h : TailC2Bounds u) : TailEquicontinuous u := by
  apply tail_equi_of_bound
  intro p
  obtain ⟨r,C,α,hr,ha,H⟩ := h p
  exact ⟨r,C,hr,H.mono fun _ hn y hy =>
    ⟨(hn.2 y hy).1.differentiableAt (by norm_num),(hn.2 y hy).2.1⟩⟩

theorem equi_deriv (h : TailC2Bounds u) :
    TailEquicontinuous (fun n => D (u n)) := by
  apply tail_equi_of_bound
  intro p
  obtain ⟨r,C,α,hr,ha,H⟩ := h p
  exact ⟨r,C,hr,H.mono fun _ hn y hy =>
    ⟨((hn.2 y hy).1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num),
      (hn.2 y hy).2.2.1⟩⟩

theorem equi_second (h : TailC2Bounds u) :
    TailEquicontinuous (fun n => D (D (u n))) := by
  apply tail_equi_of_holder
  intro p
  obtain ⟨r,C,α,hr,ha,H⟩ := h p
  exact ⟨r,C,α,hr,ha,H.mono fun _ hn y hy => (hn.2 y hy).2.2.2⟩

theorem regular_along (h : TailC2Bounds u) {x : ℕ → E} {p : E}
    (hx : Tendsto x atTop (𝓝 p)) :
    ∀ᶠ n in atTop, ContDiffAt ℝ 2 (u n) (x n) := by
  obtain ⟨r,C,α,hr,ha,H⟩ := h p
  filter_upwards [H, hx.eventually (ball_mem_nhds p hr)] with n hn hx'
  exact (hn.2 _ hx').1

end TailC2Bounds

end Ricci5.Kummer.ChartCompactness
