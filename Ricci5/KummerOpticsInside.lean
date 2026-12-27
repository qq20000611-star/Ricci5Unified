import Ricci5.KummerOpticsOrder
import Ricci5.KummerMicroscopeGrid

/-! # Recover uniform bounds and small Hölder forcing near a varying observation center -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

open Reading (Admits early start center)
open Microscope (atTime)
variable {S s v u : ℝ} {p : Ultrafilter I} {σ δ τ R₀ D : I → ℝ}

variable {D₀ : Set Y}

theorem unit (k : Fraction α) (m : D₀ ∈ 𝓝[slab 1] z)
    (h : ∀ᶠ i in l, (∀ y ∈ D₀, Smooth 1 (f i) y) ∧ Whole D₀ (tower 1 (f i)) 2 α 1) :
    Good l 1 α z false f :=
  Envelope.bound ⟨_,m,1,zero_le_one,h⟩ k

theorem inhom (m : D₀ ∈ 𝓝[slab 1] z) (d : Tendsto D l (𝓝 0))
    (h : ∀ᶠ i in l, Bdd D₀ (f i) (D i) ∧ Osc D₀ (f i) α (D i)) :
    Good l 1 α z true f := by
  change Decays _ _ _ _ _
  constructor
  · refine ⟨_,m,fun ε e => ?_⟩
    filter_upwards [h,d.eventually (ge_mem_nhds e)] with i u q using u.1.mono q
  intro ε e
  refine ⟨_,m,?_⟩
  filter_upwards [h,d.eventually (ge_mem_nhds e)] with i u q using u.2.mono q

theorem center_nhds (j : ∀ᶠ i in l, Admits (D i) (R₀ i) (τ i))
    (h : ∀ᶠ i in l, early (R₀ i) (τ i) = b)
    (g : Tendsto (fun i => center (D i) (R₀ i) (τ i)) l (𝓝 t)) [l.NeBot] :
    region b ∈ 𝓝[slab 1] (t,(0:E)) := by
  have e : ∀ᶠ y in 𝓝[slab 1] (t,(0:E)), y.2 ∈ closedBall (0:E) 1 :=
    mem_nhdsWithin_of_mem_nhds (continuousAt_snd (closedBall_mem_nhds _ one_pos))
  cases b
  · have r : 3/4 ≤ t := by
      apply ge_of_tendsto g
      filter_upwards [j,h] with i a u
      rw [Reading.center,le_div_iff₀ (sq_pos_of_pos a.pos)]
      linarith [Admits.not_early (T:=D i) u]
    have d : ∀ᶠ y in 𝓝[slab 1] (t,(0:E)), 1/2 ≤ y.1 :=
      mem_nhdsWithin_of_mem_nhds (continuousAt_fst (le_mem_nhds (by linarith : 1/2 < t)))
    filter_upwards [self_mem_nhdsWithin,d,e] with y u v w using ⟨⟨v,u.2⟩,w⟩
  filter_upwards [self_mem_nhdsWithin,e] with y u w using ⟨u,w⟩

end Ricci5.Optics
