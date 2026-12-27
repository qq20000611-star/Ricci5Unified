import Ricci5.KummerMicroscopeTurning

/-! # Two alternatives for the relative size of the moving annulus -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Microscope

open Kummer Kummer.AxisHeat Kummer.Main Kummer.Terminal Terminal.Mirror
open Panel
open AxialFamily (stamp at_angle stamp_on)
open Outside (duration duration_pos)
open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
open AtlasHeat
variable [FlatShape] {L : Setup} {i : Stage L} {r R s t u v c h : ℝ}
  {x : E} {z y : Y} {p : Ultrafilter ℕ}

open Upgrade Cylinder Metric
variable {I : Type*} {l : Filter I} {T : ℝ}
  {A : I → Stage L} {a : ∀ n, Focus (A n)} {σ δ : I → ℝ} {o : Spin}

variable {η τ : ℝ}
open Tracking (Track)

omit [FlatShape] in
theorem split_scales (P : Ultrafilter I) (r m : I → ℝ)
    (e : ∀ᶠ n in P, 0 < r n) (b : ∀ᶠ n in P, 0 < m n) :
    Tendsto (fun n => m n/r n) P (𝓝 0) ∨
      ∃ s, 0 ≤ s ∧ Tendsto (fun n => r n/m n) P (𝓝 s) := by
  by_cases h : ∃ M, ∀ᶠ n in P, r n/m n ≤ M
  · obtain ⟨M,h⟩ := h
    obtain ⟨s,d,t⟩ := ultra_compact (p:=P) (u:=fun n => r n/m n)
      (isCompact_Icc (a:=0) (b:=M)) (by
        filter_upwards [e,b,h] with n a c k
        exact ⟨div_nonneg a.le c.le,k⟩)
    exact Or.inr ⟨s,d.1,t⟩
  push Not at h
  have t : Tendsto (fun n => r n/m n) P atTop := by
    apply Filter.tendsto_atTop.2
    intro M
    exact (h M).mono fun _ a => a.le
  left
  simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp t

end Ricci5.Microscope
