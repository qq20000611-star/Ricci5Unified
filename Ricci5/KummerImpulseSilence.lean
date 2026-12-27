import Ricci5.KummerOpticsUniform

/-! # Pulse vanishing on an enlarged affine measurement -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Impulse

open Kummer Kummer.AxisHeat ProductAtlas AtlasHeat Parametrix
open Weighted Metric Cylinder Upgrade
open Outside (duration duration_pos ρ component)
open Outer (physical angles)
open Reading Panel CapLens Optics
open Kummer.Main (Setup)
open BaseMetric (lateral height)
open Lens (zoom)
variable [FlatShape] {L : Setup} {c : ℝ} {a : Stage L} {n : ℕ} {j : J}
    {e : 0 ≤ c+1} {p : Ultrafilter ℕ} {z y : Y} {b : Bool} {x : E} {T t s r α : ℝ}
    {U : Tensor}

theorem inside (q : Core a) (m : ‖x‖ ≤ 2) :
    CapMetric.radiusSq (CapScale.dilate q.mass (q.p + shrink L • lateral x)) ≤
      Outside.width L a.l ^ 2 := by
  rw [CapScale.dilate_radius]
  have b := mul_le_mul_of_nonneg_left (CapLens.reach (moved L q.bound m)) (sq_nonneg q.mass)
  have v : 16*q.mass ≤ Outside.width L a.l ^ 2 :=
    Outside.wide a.small a.cut a.phase q.t (Circle.exp q.u)
  have s : 256*q.mass < 1 := q.small.trans small_patch
  nlinarith [q.positive]

theorem cap_zero (q : Core a) (m : ‖z.2‖ ≤ 2) (v : Outside.Modes n) (c : ℝ) (j : J) :
    q.read c (a.pulse n v) j z = 0 := by
  have d := CapLens.inner q.positive q.small.le (moved L q.bound m)
  rw [Rescaling.normed,Reframe.record,Reframe.plate]
  simp only [Stage.pulse,Outside.zero_at (Outside.width_pos L a.small) d (inside q m),
    map_zero,Pi.zero_apply,mul_zero]

theorem core (w : Batch (L:=L) e p n) (C : ∀ i, Core (w.index i)) (m : ‖z.2‖ < 2) (j : J) :
    Decays p 1 L.p.α (load w.toArchive (fun i => .inr (C i)) (Optics.pulse w.toArchive) j) z := by
  apply Decays.zero.congr
  have u : ∀ᶠ y in 𝓝[slab 1] z, ‖y.2‖ ≤ 2 :=
    mem_nhdsWithin_of_mem_nhds (continuousAt_snd.norm.eventually (ge_mem_nhds m))
  filter_upwards [joint_snd.eventually u] with y h
  change 0 = (C y.1).radius ^ 2 * (C y.1).read c ((w.index y.1).pulse n (w.coeff y.1)) j y.2
  rw [cap_zero _ h,mul_zero]

end Ricci5.Impulse
