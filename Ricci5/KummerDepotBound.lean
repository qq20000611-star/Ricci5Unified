import Ricci5.KummerDepotCombine

/-! # The physical cap source bound along arbitrary admissible sequences -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Depot

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

open Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos)
variable {A : Stage L} {F G : Focus A}
    {B : ℕ → Stage L} {H : ∀ i, Focus (B i)} {s : ℝ}

variable (run : Parcel.Run L c p) (H₀ : ∀ i, Focus (run.index i))

theorem uniform (e₀ : L.p.m = 1000) (u : 2701 ≤ c) (d : c+1 ≤ 2996) :
    ∀ᶠ i in p, ∀ j, Terminal.Source (cyl L.slab (H₀ i).pin (H₀ i).mass) (adjusted run i j)
      L.p.α 0 (H₀ i).mass (constant L c * L.localSize (run.index i).l (H₀ i).pin (H₀ i).mass) := by
  apply eventually_all.mpr
  intro j
  have t := Meter.compact L.p.holder.pos.le one_pos (Weighted.compact true)
    (Weighted.sub true) (fun z m => decay run H₀ e₀ (by linarith) d
      (Weighted.sub true m) (Optics.within m).le j)
  filter_upwards [t,admits run.small H₀,
    run.small.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos))] with i v a h
  exact Terminal.Source.mono (source a v.1 v.2 (positive c (H₀ i)))
    (H₀ i).positive (reserve e₀ u (H₀ i) (le_of_lt h))

end Ricci5.Depot
