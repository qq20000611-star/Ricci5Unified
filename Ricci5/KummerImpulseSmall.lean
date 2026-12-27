import Ricci5.KummerImpulseFormula

/-! # Negligibility of the complete outer control term on every sampled region -/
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

open Panel.Stage.Series
variable (w : Batch (L:=L) e p n)

theorem outer (d : Scene L c n) (Q : ∀ i, Probe (w.index i)) (m : z ∈ slab 1)
    (u : ‖z.2‖ < 2) (j : J) :
    Decays p 1 L.p.α (load w.toArchive (fun i => .inl (Q i)) (Optics.pulse w.toArchive) j) z := by
  have a : ∀ᶠ y in 𝓝[slab 1] z, ‖y.2‖ ≤ 2 :=
    mem_nhdsWithin_of_mem_nhds (continuousAt_snd.norm.eventually (ge_mem_nhds u))
  by_cases h : ∀ᶠ i in p, early (Q i)
  · have f := modes Q (Reading.cost_limit w (CapLens.covers e) d) j z
    apply (f.mul ((amplitude Q h e z).mul (cut Q m u p))).congr
    filter_upwards [joint_snd.eventually a] with y s
    exact (formula _ s _ _ _).symm
  apply Decays.zero.congr
  filter_upwards [joint_snd.eventually a,joint_fst.eventually (Ultrafilter.eventually_not.mpr h),
    joint_snd.eventually self_mem_nhdsWithin] with y s r t
  rw [load,Optics.pulse,formula _ s,inactive _ t r,mul_zero]
  rfl

theorem small (d : Scene L c n) (A : ∀ i, RingAt (w.index i)) (b : Bool) :
    negligible w.toArchive A b (Optics.pulse w.toArchive) := by
  intro z s j
  rcases alternatives p A with ⟨Q,h⟩|⟨C,h⟩
  · apply (outer w d Q (Weighted.sub b s) (within s) j).congr
    filter_upwards [joint_fst.eventually h] with y t
    rw [load,load,t]
  apply (core w C (within s) j).congr
  filter_upwards [joint_fst.eventually h] with y t
  rw [load,load,t]

end Ricci5.Impulse
