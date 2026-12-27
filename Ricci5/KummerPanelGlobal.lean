import Ricci5.KummerPanelFlatLimit

/-! # Reduction of global rigidity to the scaled reader estimates -/
set_option maxHeartbeats 380000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Panel

open Kummer Kummer.AxisHeat Kummer.Main
open ProductAtlas AtlasHeat Parametrix
open AxialFamily Outside
variable [FlatShape] {s : Setup} {l t r T M : ℝ} {H : Setup.Triple}
  {U F : Tensor} {n : ℕ} {f : BaseMetric.Path}

open SliceHeat

namespace Stage
variable {i : Stage s} {v : Modes n} {D : Tensor}

open Weighted Cylinder
variable {K : Type} {a : Scope i K}

variable {L : ∀ i : Stage s, Scope i K} {p : Ultrafilter ℕ}

namespace Series
variable (w : Series L p n)

open Outer (physical angles)
variable {z : Y} {c : ℝ}

structure CoverBounds (w : Series L p n) (c : ℝ) : Prop where
  bound : ∀ z ∈ Puncture.exterior physical (duration s), ∀ j,
    Puncture.Bound p s.p.α (w.exterior j) z
  initial : ∀ x, 0 < Outside.ρ x → ∀ j, Controlled p 1 s.p.α (w.exterior j) (0,x)
  weight : ∃ M ≥ 0, ∀ z ∈ Puncture.exterior physical (duration s), ∀ j, ∀ᶠ i in p,
    |w.exterior j i z| * Outside.ρ z.2 ≤ M
  terminal : ∀ j, ∃ M, Puncture.VanishesAt p angles s.z (duration s) c M (w.exterior j)
  source : ∀ z ∈ Puncture.exterior physical (duration s), ∀ j,
    Tendsto (fun i => component (w.F i) j z) p (𝓝 0)

theorem global (a : Scene s c n) (r : w.CoverBounds c) (j : J) :
    Puncture.Global p s.p.α a (parity_sq (odd j)) (fun i => w.coeff i j) (w.exterior j) := by
  obtain ⟨R,d,e⟩ := r.weight
  refine ⟨⟨1,Eventually.of_forall (w.cost_le j)⟩,⟨fun z h => r.bound z h j,
    fun x h => ⟨r.initial x h j,Eventually.of_forall fun i => w.zero j i x⟩,
    fun _ h z _ => Eventually.of_forall fun i => w.periodic j i h z,
    R,d,fun z h => e z h j⟩,?_,r.terminal j⟩
  intro z h
  have m := (w.difference h (r.bound z h) j).add (r.source z h j)
  rw [zero_add] at m
  apply m.congr'
  filter_upwards [w.limit_law h j a] with i k
  rw [k]
  ring

theorem extinguished (a : Scene s c n) (r : w.CoverBounds c) (j : J) :
    Tendsto (fun i => w.coeff i j) p (𝓝 0) ∧
      ∀ z : Y, z.1 ∈ Ico 0 (duration s) → 0 < Outside.ρ z.2 →
        Cylinder.limit p (w.exterior j) z = 0 :=
  Puncture.Global.zero s.p.holder (w.global a r j)

end Series

end Stage

end Ricci5.Panel
