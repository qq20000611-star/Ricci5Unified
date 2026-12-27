import Ricci5.KummerWorldIso
import Ricci5.KummerWorldHeatSeed

/-! # Isometries in both directions between the fixed manifold and heat charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.World

open Motion LocalMetric HeatGauge
variable {X : Type*} [TopologicalSpace X] {t s u T : ℝ}
  {p q : ℝ × X} {z y : Z} {x w : Space5} {a b : X}

variable {A B C : Tile X} {U : Set ℝ} {F G : Map}

open Metric
variable {f g : ℝ → X} {L : Atlas X U} {I K : Set ℝ}

variable {D : Strip X U} {σ : Space5 → X} {P Q : Space5 → Space5}

open scoped Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space5 M] [IsManifold 𝓘(ℝ,Space5) ∞ M]

variable [CompactSpace X] [T2Space X] {r : HeatAtlas X U} {o : IsOpen U}
  {u₀ : IsPreconnected U} (e : Seed (r.strip o u₀) s M)

omit [IsManifold 𝓘(ℝ,Space5) ∞ M] in
theorem Seed.heat_read (ht : t ∈ U) (p : M) (m : A ∈ r.tiles)
    (b : (t,e.position t ht p) ∈ A.source) :
    ∃ P, MetricChangeAt (e.view p t) (A.metric t) P (chartAt Space5 p p) ∧
      P (chartAt Space5 p p) = A.code (t,e.position t ht p) := by
  let y := (t,e.position t ht p)
  let v := A.chart y
  obtain ⟨d,l,c⟩ := r.region m (A.maps b)
  have w : move d.G v = v := by
    have f := d.pair.inverse_left v
    change move d.F v = v at c
    rwa [c] at f
  have q : y ∈ d.tile.source :=
    ⟨b,show move d.G v ∈ d.patch by rw [w]; exact l⟩
  obtain ⟨P,h,a⟩ := e.reading ht p (A:=d.tile) ⟨A,m,d,rfl⟩ q
  have b₀ : d.tile.code y = v.2 := congrArg Prod.snd w
  have k : P (chartAt Space5 p p) = v.2 := a.trans b₀
  have j : ∀ᶠ z in 𝓝 (move d.F v), Gauged A.metric z := by
    rw [show move d.F v = v from c]
    exact (A.openT.eventually_mem (A.maps b)).mono (r.gauged _ m)
  have d₀ := Intrinsic.pull_change (P:=sl d.F t) (h:=A.metric t) (x:=v.2)
    ((sl_smooth (d.pair.direct.contDiffAt (x:=v))).of_le (by simp))
    (Gauged.regular (z:=move d.F v) j) (d.pair.basis v)
  refine ⟨sl d.F t ∘ P,compose h ?_,?_⟩
  · rw [k]
    exact d₀
  rw [Function.comp_apply,k]
  exact congrArg Prod.snd c

omit [IsManifold 𝓘(ℝ,Space5) ∞ M] in
theorem Seed.heat_return (ht : t ∈ U) (p : M) (m : A ∈ r.tiles)
    (b : (t,e.position t ht p) ∈ A.source) :
    ∃ Q, MetricChangeAt (A.metric t) (e.view p t) Q (A.code (t,e.position t ht p)) ∧
      Q (A.code (t,e.position t ht p)) = chartAt Space5 p p := by
  obtain ⟨P,h,a⟩ := e.heat_read ht p m b
  rw [←a]
  exact invert h

end Ricci5.World
