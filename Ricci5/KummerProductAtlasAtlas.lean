import Ricci5.KummerProductAtlasDerivative
import Ricci5.KummerProductAtlasMetric

/-! # The tensor parabolic atlas on the resolved product -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer
open scoped Manifold
variable {x y : Circle} {t z w : ℝ}

open Kummer.AxisHeat
variable [FlatShape]

open AtlasHeat Parametrix

abbrev Tensor := Section FiveManifold J
variable {T α : ℝ} {z : Y} {a b : Site} {p : ℝ × FiveManifold} {U W : Tensor}

def localFrame (U : Tensor) (a : Site) := a.frame (operator (a.take U))

structure Admissible (T α : ℝ) (U : Tensor) : Prop where
  time : 0 < T
  point : ∀ (a : Site) (z : Y), z.2 ∈ a.chart.target → z ∈ slab T →
    (∀ c, Smooth T (a.take U c) z) ∧ (sq (live (a.take U) z)).PosDef ∧
    Regular T α (operator (a.take U)) z

namespace Admissible
variable (h : Admissible T α U)

def atlas (h : Admissible T α U) : Parabolic FiveManifold J T α where
  frames := Set.range (localFrame U)
  regular := by
    rintro _ ⟨a,rfl⟩ z m l
    exact (h.point a z (((localFrame U a).target).mp m) l).2.2
  smooth := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ u m n
    exact ⟨Site.smooth (a:=a) (b:=b) m n,Site.smooth_matrix (a:=a) (b:=b) m n _ _⟩
  covers := by
    intro p
    obtain ⟨a,m⟩ := Site.cover p
    exact ⟨_,⟨a,rfl⟩,m⟩
  positive := by
    rintro _ ⟨a,rfl⟩ z m l
    obtain ⟨s,k,_⟩ := h.point a z (((localFrame U a).target).mp m) l
    exact elliptic (G:=layer (a.take U)) (B:=raise (a.take U)) (layer_metric s k)

theorem mem (a : Site) : localFrame U a ∈ h.atlas.frames := ⟨a,rfl⟩

include h in
theorem transfer (f : p ∈ (localFrame U a).map.source)
    (g : p ∈ (localFrame U b).map.source)
    (s : At T (localFrame U a) W p) : At T (localFrame U b) W p := by
  let L := ContinuousLinearEquiv.refl ℝ E
  exact ((localFrame U b).at_adjust L).mp (At.transfer
    (h.atlas.adjusted L (h.mem b)) (h.atlas.adjusted L (h.mem a))
      (((localFrame U b).source_adjust L).mpr g)
      (((localFrame U a).source_adjust L).mpr f)
      (((localFrame U a).at_adjust L).mpr s))

end Admissible

end Ricci5.ProductAtlas
