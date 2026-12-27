import Ricci5.KummerImpulseRatio

/-! # Uniform Hölder control of all moving gates -/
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

variable {B : ℕ → Stage L} (Q : ∀ i, Probe (B i))
open Kummer.Radial
open Tracking (Track)

def gate (q : Probe a) (y : Y) := Outside.gate (size q) (posn q y)

theorem cut (s : z ∈ slab 1) (m : ‖z.2‖ < 2) (p : Ultrafilter ℕ) :
    Controlled p 1 L.p.α (fun i => gate (Q i)) z := by
  by_cases h : ∀ᶠ i in p, ρ (Q i).x ≤ 4*size (Q i)
  · have d := (ratio Q m h).drop L.p.holder.pos L.p.holder.lt.le
    have f := Tracking.scalar d (d.joint_of_tendsto (F:=Cylinder.limit (p : Filter ℕ) (fun i => argument (Q i))) s
      L.p.holder.pos (d.point s))
    have u : ContDiff ℝ ∞ (fun r : ℝ => 1 - cutoff (r^2)) :=
      contDiff_const.sub (cutoff_smooth.comp (contDiff_id.pow 2))
    apply (f.comp (u.contDiffAt.of_le (by simp))).control.congr
    filter_upwards with v
    simp only [gate,Outside.gate,argument,div_pow]
  apply (Controlled.const 1).congr
  have a : ∀ᶠ y in 𝓝[slab 1] z, ‖y.2‖ ≤ 2 :=
    mem_nhdsWithin_of_mem_nhds (continuousAt_snd.norm.eventually (ge_mem_nhds m))
  filter_upwards [joint_fst.eventually (Ultrafilter.eventually_not.mpr h),
    joint_snd.eventually a] with y b f
  have u : ρ (Q y.1).x/2 < ρ (posn (Q y.1) y.2) := ((Q y.1).valid.separate f).1
  exact (Outside.gate_outer (wide (Q y.1)) (x:=posn _ _) (by linarith)).symm

end Ricci5.Impulse
