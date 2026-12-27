import Ricci5.KummerCliffPlane
import Ricci5.KummerChannelEndpoint

/-! # An intrinsic singularity criterion on the zero section -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open EguchiHanson LocalMetric AdaptedGeometry
open scoped Matrix
variable {T : ℝ} {A G : ℝ → MetricField} {a : ℝ → ℝ}

open Intrinsic Channel

structure Limit (T : ℝ) (A : ℝ → MetricField) (a : ℝ → ℝ) (g : Space4 → Mat4) : Prop where
  positive : ∀ᶠ t in 𝓝[<] T, 0 < a t
  shrink : Tendsto a (𝓝[<] T) (𝓝 0)
  mirror : ∀ᶠ t in 𝓝[<] T, Mirror (A t)
  smooth : ∀ᶠ t in 𝓝[<] T, Tangential (A t) 0 0
  jets : MetricTwoJetLimit (𝓝[<] T) (fun _ => (0:Space4)) 0 (fun t => restrict (a t) (A t)) g

variable {X : Type*} [TopologicalSpace X] {α : ℝ} {g : Space4 → Mat4}
  {r : RawAtlas X T α (Ioo 0 T)}

theorem Limit.escape (d : Limit T A a g) (w : Window r A (fun _ => 0))
    (h : (g 0).PosDef) (n : coordinateSectional g 0 0 1 ≠ 0) :
    World.Escape r.atlas T := by
  have k := d.jets.sectional h.det_pos.ne' 0 1 (planeGram_pos h (by decide : (0:Fin 4) ≠ 1)).ne'
  have p : Tendsto (fun t => a t ^ 2) (𝓝[<] T) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using d.shrink.pow 2,d.positive.mono fun _ u => sq_pos_of_pos u⟩
  have inf := k.abs.pos_mul_atTop (abs_pos.mpr n) p.inv_tendsto_nhdsGT_zero
  intro C
  filter_upwards [d.positive,d.smooth,d.mirror,w.meets,inf.eventually (eventually_ge_atTop C)]
    with t e v m b l
  obtain ⟨B,u,F,i,z⟩ := b
  refine ⟨B,u,F 0,i,l.trans ?_⟩
  change |coordinateSectional (restrict (a t) (A t)) 0 0 1| * (a t ^ 2)⁻¹ ≤ _
  rw [← div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos e),mul_comm]
  exact control z e m v

end Ricci5.Cliff
