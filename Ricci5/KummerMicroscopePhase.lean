import Ricci5.KummerTrackingFactors

/-! # A normalized phase is jointly asymptotic to its central direction -/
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

namespace Grid
variable (g : Grid l a σ δ T z)
include g

open Tracking

theorem track (d : Tendsto (fun n => (a n).face) l (𝓝 o)) :
    Track l T L.p.α (fun n => phase (a n) (σ n) (δ n)) z o := by
  apply Tracking.pi
  intro j
  let f := fun n y => phase (a n) (σ n) (δ n) y j - (a n).face j
  have m : Track l T L.p.α f z 0 := scalar (g.flat j).controlled (fade (g.flat j).fade)
  have r := m.prod (Tracking.const (tendsto_pi_nhds.mp d j) T L.p.α z)
  exact (r.comp (u:=fun q => q.1+q.2) (by fun_prop)).congr
    (Eventually.of_forall fun _ => sub_add_cancel _ _) (zero_add _)

theorem joint (d : Tendsto (fun n => (a n).face) l (𝓝 o)) :
    Tendsto (fun v : I × Y => phase (a v.1) (σ v.1) (δ v.1) v.2)
      (Upgrade.joint l T z) (𝓝 o) := (g.track d).limit

omit g in
theorem select (p : Ultrafilter I) (a : ∀ n, Focus (A n)) :
    ∃ o ∈ Mark.directions, Tendsto (fun n => (a n).face) p (𝓝 o) :=
  ultra_compact Mark.directions_compact (Eventually.of_forall fun n => (a n).direction)

omit g in
theorem transition (a : ∀ n, Focus (A n)) (m : Tendsto (fun n => (A n).l) l (𝓝[>] 0)) :
    Tendsto (fun n => Real.sqrt (a n).mass / (a n).extent) l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Real.sqrt_nonneg _) (a n).long.le)
    (Eventually.of_forall fun n => (a n).root_bound)
  simpa only [mul_zero,Function.comp_apply] using
    (((L.price_zero (d:=1/2) (by norm_num) 1).comp m).const_mul 2)

omit g in
theorem inner (a : ∀ n, Focus (A n)) (m : Tendsto (fun n => (A n).l) l (𝓝[>] 0)) :
    Tendsto (fun n => (a n).mass / (a n).extent) l (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun n => div_nonneg (a n).positive.le (a n).long.le)
    (Eventually.of_forall fun n => div_le_div_of_nonneg_right (a n).mass_root (a n).long.le)
    (transition a m)

end Grid

end Ricci5.Microscope
