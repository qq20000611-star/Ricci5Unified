import Ricci5.KummerMicroscopeReduced

/-! # Compactification of the two dimensionless radii on a twisting annulus -/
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
variable [FlatShape] {L : Setup} {i : Stage L} {r R s t u v c : ℝ}
  {x : E} {z y : Y} {p : Ultrafilter ℕ}

open Upgrade Cylinder Metric
variable {I : Type*} {l : Filter I} {T : ℝ}
  {A : I → Stage L} {a : ∀ n, Focus (A n)} {σ δ : I → ℝ} {o : Spin}

variable {η τ : ℝ}
open Tracking (Track)

structure Turning (l : Filter I) (a : ∀ n, Focus (A n)) (δ : I → ℝ) (o : Spin) (η τ : ℝ) :
    Prop where
  small : Tendsto (fun n => (A n).l) l (𝓝[>] 0)
  pos : ∀ᶠ n in l, 0 < δ n
  central : Tendsto (fun n => (a n).face) l (𝓝 o)
  band : Mark.Band o
  outer : Tendsto (fun n => δ n^2/(a n).mass) l (𝓝 η)
  inner : Tendsto (fun n => (a n).mass/δ n) l (𝓝 τ)

namespace Turning
variable (h : Turning l a δ o η τ)
include h

theorem slow : Tendsto (fun n => δ n/(a n).extent) l (𝓝 0) := by
  have v := h.outer.sqrt.mul (Grid.transition a h.small)
  rw [mul_zero] at v
  apply v.congr'
  filter_upwards [h.pos] with n d
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq d.le]
  have m := Real.sqrt_pos.mpr (a n).positive
  have e := (a n).long
  field_simp

theorem collapse : Tendsto δ l (𝓝 0) := by
  refine squeeze_zero' (h.pos.mono fun _ e => e.le) ?_ h.slow
  filter_upwards [h.pos] with n d
  exact le_div_self d.le (a n).long (by linarith [(a n).short])

theorem gap [l.NeBot] : η*τ = 0 := by
  have j : Tendsto δ l (𝓝 (η*τ)) := by
    apply (h.outer.mul h.inner).congr'
    filter_upwards [h.pos] with n m
    have := (a n).positive
    field_simp
  exact tendsto_nhds_unique j h.collapse

theorem grid (d : ∃ C : ℝ, ∀ᶠ n in l, |σ n - (a n).t| ≤ C * δ n^2)
    (g : ∀ᶠ v in joint l T z, atTime (σ v.1) (δ v.1) v.2 ∈ Icc 0 (A v.1).T) :
    Grid l a σ δ T z := ⟨h.pos,h.slow,d,g⟩

end Turning

end Ricci5.Microscope
