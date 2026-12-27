import Ricci5.KummerRhythmOscillation

/-! # Uniform spatial oscillation upgrades pointwise convergence to a moving axial observation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Rhythm

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration)
open Panel (Stage)
open Pencil (Stroke)
open MomentFlow (axis raw)
open Kummer.Terminal (Slot)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t r u c M l : ℝ} {s : Slot} {L : Setup}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
variable (m : t ∈ Ico 0 (duration L)) (k : Tendsto Z d (𝓝 X)) (g : ∀ᶠ i in d, Z i ∈ L.ball l)

theorem mild (h : X ∈ L.ball l) (a : AxialFamily.Cut L.slab T)
    (z : Y) (n : z ∈ slab T) : Mild T L.p.α (Canvas.current (path L l X)) z := by
  have r (s : Slot) : Mild T L.p.α
      (fun y => axis L l X y.1 (BaseMetric.height y.2) s) z :=
    Mild.pi (g:=fun i y => axis L l X y.1 (BaseMetric.height y.2) s i)
      fun i => ProductAtlas.mild L.p.holder (sample h a i s)
  have j : T < duration L := lt_sub_iff_add_lt.mpr (by rw [add_comm]; exact a.final)
  refine ((r .v).prod ((r .z).prod ((r .zz).prod (r .t)))).congr n ?_
  filter_upwards [self_mem_nhdsWithin] with y e
  exact (read h (Canvas.smaller j e) _).symm

include m k g

theorem axis_limit {A : I → ℝ} (a : Tendsto A d (𝓝 u)) (s : Slot) :
    Tendsto (fun i => axis L l (Z i) t (A i) s) d (𝓝 (axis L l X t u s)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  obtain ⟨M,b⟩ := common L l j
  have e := tendsto_pi_nhds.mp (MomentFlow.axis_limit k L l t u s) j
  apply Metric.tendsto_nhds.mpr
  intro ε h
  obtain ⟨r,hr,w⟩ := AxisHeat.small_modulus L.p.holder.pos M (half_pos h)
  filter_upwards [g,Metric.tendsto_nhds.mp e _ (half_pos h),
    Metric.tendsto_nhds.mp a _ hr] with i v p q
  refine lt_of_le_of_lt (dist_triangle _ (axis L l (Z i) t u s j) _) ?_
  apply add_lt_of_lt_sub_right
  have z : Terminal.distP (L.b+t,u) (L.b+t,A i) ≤ r := by
    simpa [Terminal.distP,Real.dist_eq] using q.le
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (b _ v s (inside m u) (inside m (A i)) hr z) (by linarith)

theorem curve_limit {A : I → ℝ} (a : Tendsto A d (𝓝 u)) :
    Tendsto (fun i => line L l (Z i) t (A i)) d (𝓝 (line L l X t u)) :=
  (axis_limit m k g a .v).prodMk_nhds ((axis_limit m k g a .z).prodMk_nhds
    ((axis_limit m k g a .zz).prodMk_nhds (axis_limit m k g a .t)))

end Ricci5.Rhythm
