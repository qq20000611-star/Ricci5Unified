import Ricci5.KummerGaugeBoundGlobal

/-! # Two-sided scalar control by a single local barrier on a heat atlas -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.GaugeBound

open LocalMetric LocalMetric.ShiftedSlice
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
local notation "R₀" => curvatureMatrix
local notation "C₀" => connectionMatrix
variable {g : MetricField} {f h : Space5 → ℝ} {x : Space5} {i j k l a b : Index5}

open Motion
open ScalarFlow
variable {u v : Family} {z y : Z} {t : ℝ}

variable {F G : Z → ℝ} {c T s C D K : ℝ}

open World
variable {X : Type*} [TopologicalSpace X] {r : HeatAtlas X (Ioo 0 T)}
  {A : Tile X} {p : ℝ × X} {H J : ℝ × X → ℝ}

structure Shield (r : HeatAtlas X (Ioo 0 T)) (H : ℝ × X → ℝ) (C K : ℝ) : Prop where
  positive : ∀ p : ℝ × X, p.1 ∈ Ioo 0 T → 0 ≤ H p
  zone : ∀ p : ℝ × X, p.1 ∈ Ioo 0 T → ∃ A ∈ r.tiles, ∃ z ∈ A.target, A.point z = p ∧
    Test (H ∘ A.point) z ∧ ∃ d, Barrier.Zone C K d (energy (A.metric z.1) z.2)
      (cost A.metric (H ∘ A.point) z)

theorem Shield.upper (b : Shield r H C K) :
    Upper r (fun p => value r p + 64*C^2*H p) (Barrier.budget C K) := by
  intro p a
  obtain ⟨A,m,z,l,e,d,_,w⟩ := b.zone p a
  subst p
  obtain ⟨u,v⟩ := local_test m a l
  let c := 64*C^2
  refine ⟨A,m,z,l,rfl,u.add (d.scale c),?_⟩
  apply (u.cost_add (d.scale c) A.metric).trans_le
  rw [v,d.cost_scale]
  exact w.bound

theorem Shield.bound [CompactSpace X] (b : Shield r H C K) (a : s ∈ Ioo 0 T) :
    ∃ L, World.Bounded r s L := by
  obtain ⟨U,d⟩ := b.upper.uniform a
  obtain ⟨L,l⟩ := (lower r).uniform a
  refine ⟨max L U,?_⟩
  intro t h i A m x v
  have e : value r (t,A.read (t,x)) = scalar (A.metric t) x := read m h v
  have n := b.positive (t,A.read (t,x)) h
  have k : t ∈ Ico s T := ⟨i,h.2⟩
  have g := (d t k (A.read (t,x))).trans (le_max_right L U)
  have q := (l t k (A.read (t,x))).trans (le_max_left L U)
  rw [← e]
  exact abs_le.mpr ⟨by linarith only [q],
    (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 64*C^2) n)).trans g⟩

open scoped Manifold
variable [CompactSpace X] [T2Space X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Space5 M] [IsManifold 𝓘(ℝ,Space5) ∞ M]
  [CompactSpace M] [T2Space M]

theorem Shield.endpoint (b : Shield r H C K) (l : Label r s M) (k : s ∈ Ioo 0 T)
    (e : Escape r T) : FiniteMaximalBoundedScalarOn M := by
  obtain ⟨_,w⟩ := b.bound k
  exact World.endpoint l k w e

end Ricci5.GaugeBound
