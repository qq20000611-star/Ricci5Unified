import Ricci5.KummerWorldInitial
import Ricci5.KummerWorldRegion

/-! # C¹ regularity of the slice persists through local gauge changes -/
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

structure Label (r : HeatAtlas X U) (s : ℝ) (M : Type*) [TopologicalSpace M] [ChartedSpace Space5 M] where
  identify : M ≃ₜ X
  forward : ∀ A ∈ r.tiles, ∀ p : M, (s,identify p) ∈ A.source →
    ContDiffAt ℝ 1 (fun x => A.code (s,identify ((chartAt Space5 p).symm x))) (chartAt Space5 p p)
  reverse : ∀ A ∈ r.tiles, ∀ p : M, (s,identify p) ∈ A.source →
    ContDiffAt ℝ 1 (fun x => chartAt Space5 p (identify.symm (A.read (s,x)))) (A.code (s,identify p))

variable {r : HeatAtlas X U}

def HeatAtlas.strip (r : HeatAtlas X U) (o : IsOpen U) (u : IsPreconnected U) : Strip X U :=
  ⟨r.straighten,o,u⟩

def Label.mark (l : Label r s M) (o : IsOpen U) (u : IsPreconnected U) :
    Marking (r.strip o u) s M where
  identify := l.identify
  forward := by
    rintro _ ⟨A,m,d,rfl⟩ p a
    have c := l.forward A m p a.1
    have e : ContDiff ℝ 1 (sl d.G s) :=
      (d.pair.inverse.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (contDiff_const.prodMk contDiff_id)
    exact e.contDiffAt.comp _ c
  reverse := by
    rintro _ ⟨A,m,d,rfl⟩ p a
    have c := l.reverse A m p a.1
    have e : ContDiff ℝ 1 (sl d.F s) :=
      (d.pair.direct.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp (contDiff_const.prodMk contDiff_id)
    have f : sl d.F s (d.tile.code (s,l.identify p)) = A.code (s,l.identify p) :=
      d.pair.right (A.chart (s,l.identify p))
    rw [←f] at c
    exact c.comp _ e.contDiffAt

theorem Label.seed [CompactSpace X] [T2Space X] [CompactSpace M] [T2Space M]
    (l : Label r s M) (k : s ∈ U) (o : IsOpen U) (u : IsPreconnected U) :
    Nonempty (Seed (r.strip o u) s M) := (l.mark o u).seed k

end Ricci5.World
