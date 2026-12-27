import Ricci5.KummerWorldReading
import Ricci5.FlowRegularity

/-! # Curvature readouts in an arbitrary moving heat atlas -/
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

def Bounded (r : HeatAtlas X U) (s K : ℝ) : Prop :=
  ∀ t ∈ U, s ≤ t → ∀ A ∈ r.tiles, ∀ x, (t,x) ∈ A.target → |scalar (A.metric t) x| ≤ K

def Escape (r : HeatAtlas X U) (T : ℝ) : Prop :=
  ∀ B : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ A ∈ r.tiles, ∃ x, (t,x) ∈ A.target ∧ B ≤ riemannNorm (A.metric t) x

variable (steps : ∀ t ∈ Ico 0 T, t+s ∈ U)

theorem Seed.bound {K : ℝ} (w : Bounded r s K) (ht : t ∈ Ico 0 T) (p : M) :
    |(e.flow steps).scalar t p| ≤ K := by
  let a := e.position (t+s) (steps t ht) p
  obtain ⟨A,m,h⟩ := r.covers (t+s,a) (steps t ht)
  obtain ⟨P,i,q⟩ := e.heat_read (steps t ht) p m h
  change |scalar (e.view p (t+s)) (chartAt Space5 p p)| ≤ K
  rw [i.scalar,q]
  exact w _ (steps t ht) (le_add_of_nonneg_left ht.1) _ m _ (A.maps h)

theorem Seed.peak [CompactSpace M] (ht : t ∈ Ico 0 T)
    (m : A ∈ r.tiles) (v : (t+s,x) ∈ A.target) :
    riemannNorm (A.metric (t+s)) x ≤ (e.flow steps).peak t := by
  let q := e.position (t+s) (steps t ht)
  let p := q.symm (A.read (t+s,x))
  have c : (t+s,e.position (t+s) (steps t ht) p) = A.point (t+s,x) :=
    Prod.ext rfl (q.apply_symm_apply _)
  obtain ⟨P,i,d⟩ := e.heat_read (steps t ht) p m (by rw [c]; exact A.reads v)
  rw [c,Tile.point,A.right (t+s,x) v] at d
  have h : (e.flow steps).riemannNorm t p = riemannNorm (A.metric (t+s)) x :=
    i.riemannNorm.trans (congrArg _ d)
  rw [←h]
  exact le_csSup (isCompact_range ((e.flow steps).continuous_riemannNorm_slice ht)).bddAbove
    (mem_range_self _)

end Ricci5.World
