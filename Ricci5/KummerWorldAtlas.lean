import Ricci5.KummerWorldTile

/-! # Parabolic and stationary systems of charts on an open time interval -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.World

open Motion LocalMetric HeatGauge
variable {X : Type*} [TopologicalSpace X] {t s u T : ℝ}
  {p q : ℝ × X} {z y : Z} {x w : Space5} {a b : X}

variable {A B C : Tile X} {U : Set ℝ} {F G : Map}

structure HeatAtlas (X : Type*) [TopologicalSpace X] (U : Set ℝ) where
  tiles : Set (Tile X)
  covers : ∀ p : ℝ × X, p.1 ∈ U → ∃ A ∈ tiles, p ∈ A.source
  gauged : ∀ A ∈ tiles, ∀ z ∈ A.target, Gauged A.metric z
  smooth : ∀ A ∈ tiles, ∀ z ∈ A.target, ∀ i j, ContDiffAt ℝ ∞ (inverseEntry A.metric i j) z
  overlap : ∀ A ∈ tiles, ∀ B ∈ tiles, ∀ z ∈ A.target, A.point z ∈ B.source →
    HeatChange (A.trans B) A.metric B.metric z

structure Atlas (X : Type*) [TopologicalSpace X] (U : Set ℝ) where
  tiles : Set (Tile X)
  covers : ∀ p : ℝ × X, p.1 ∈ U → ∃ A ∈ tiles, p ∈ A.source
  solves : ∀ A ∈ tiles, ∀ z ∈ A.target, Solution A.metric z
  overlap : ∀ A ∈ tiles, ∀ B ∈ tiles, ∀ z ∈ A.target, A.point z ∈ B.source →
    Overlap (A.trans B) A.metric B.metric z

structure Region (A : Tile X) where
  F : Map
  G : Map
  pair : Pair F G
  patch : Set Z
  op : IsOpen patch
  part : MapsTo (move F) patch A.target
  drift : ∀ z ∈ patch, Follows F A.metric z
  sol : ∀ z ∈ patch, Solution (pull F A.metric) z

theorem HeatAtlas.region (r : HeatAtlas X U) (m : A ∈ r.tiles) (h : z ∈ A.target) :
    ∃ d : Region A, z ∈ d.patch ∧ move d.F z = z := by
  have w : ∀ᶠ y in 𝓝 z, y ∈ A.target := A.openT.mem_nhds h
  obtain ⟨F,G,e,a,v⟩ := gauge_change (g:=A.metric)
    (w.mono (r.gauged A m)) (w.mono (r.smooth A m))
  have c : ContinuousAt (move F) z := (move_smooth e.direct.contDiffAt).continuousAt
  have u := c.eventually (A.openT.mem_nhds (show move F z ∈ A.target by rwa [a]))
  obtain ⟨P,q,b,y⟩ := mem_nhds_iff.mp (u.and v)
  exact ⟨⟨F,G,e,P,b,fun _ j => (q j).1,fun _ j => (q j).2.1,fun _ j => (q j).2.2⟩,y,a⟩

end Ricci5.World
