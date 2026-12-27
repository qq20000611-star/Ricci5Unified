import Ricci5.KummerWorldAtlas

/-! # Changing spacetime charts by their local gauge flows -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.World

open Motion LocalMetric HeatGauge
variable {X : Type*} [TopologicalSpace X] {t s u T : ℝ}
  {p q : ℝ × X} {z y : Z} {x w : Space5} {a b : X}

variable {A B C : Tile X} {U : Set ℝ} {F G : Map}

namespace Region
variable (d : Region A) (e : Region B)

def tile : Tile X where
  code := d.G ∘ A.chart
  read := A.read ∘ move d.F
  source := A.source ∩ (move d.G ∘ A.chart) ⁻¹' d.patch
  target := d.patch
  openS := ((continuous_fst.prodMk d.pair.inverse.continuous).comp_continuousOn
    (show ContinuousOn A.chart A.source from fun _ h => (A.chart_at h).continuousWithinAt)
      ).isOpen_inter_preimage A.openS d.op
  openT := d.op
  forward := fun _ h => h.2
  back := by
    intro z h
    change A.point (move d.F z) ∈ _
    refine ⟨A.reads (d.part h),?_⟩
    change move d.G (A.chart (A.point (move d.F z))) ∈ d.patch
    rwa [A.self (d.part h),d.pair.inverse_left]
  left := by
    intro p h
    change A.read (move d.F (move d.G (A.chart p))) = _
    rw [d.pair.inverse_right]
    exact A.left _ h.1
  right := by
    intro z h
    change d.G (A.chart (A.point (move d.F z))) = _
    rw [A.self (d.part h),d.pair.left]
  continuous := fun p h =>
    (d.pair.inverse.continuous.continuousAt.comp (A.chart_at h.1)).continuousWithinAt
  inverse := A.inverse.comp (continuous_fst.prodMk d.pair.direct.continuous).continuousOn d.part
  metric := pull d.F A.metric

theorem change : d.tile.trans e.tile = relative d.F (A.trans B) e.G := rfl

theorem compatible (r : HeatAtlas X U) (m : A ∈ r.tiles) (l : B ∈ r.tiles)
    (u : z ∈ d.tile.target) (v : d.tile.point z ∈ e.tile.source) :
    Overlap (d.tile.trans e.tile) d.tile.metric e.tile.metric z := by
  have t := r.overlap A m B l (move d.F z) (d.part u) v.1
  exact e.pair.overlap (P:=A.trans B) (F:=d.F) d.pair.direct.contDiffAt (d.drift _ u) (e.drift _ v.2) t

end Region

namespace HeatAtlas
variable (r : HeatAtlas X U)

def straighten : Atlas X U where
  tiles := {A | ∃ B ∈ r.tiles, ∃ d : Region B, A = d.tile}
  covers := by
    intro p h
    obtain ⟨A,m,l⟩ := r.covers p h
    obtain ⟨d,u,q⟩ := r.region m (A.maps l)
    refine ⟨d.tile,⟨A,m,d,rfl⟩,l,?_⟩
    change move d.G (A.chart p) ∈ d.patch
    rwa [←q,d.pair.inverse_left]
  solves := by
    rintro _ ⟨A,m,d,rfl⟩ z u
    exact d.sol _ u
  overlap := by
    rintro _ ⟨A,m,d,rfl⟩ _ ⟨B,l,e,rfl⟩ z u v
    exact d.compatible e r m l u v

end HeatAtlas

end Ricci5.World
