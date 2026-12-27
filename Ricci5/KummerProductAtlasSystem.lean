import Ricci5.KummerProductAtlasCompatible
import Ricci5.KummerProductAtlasRegular
import Ricci5.KummerAtlasHeatInverse

/-! # Sufficient conditions on the background metric in the original product coordinates -/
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

variable {T α : ℝ} {z : Y} {a b : Site} {p : ℝ × FiveManifold} {U W : Tensor}

def RegularField (T α : ℝ) (U : Tensor) :=
  ∀ (a : Site) (z : Y), z.2 ∈ a.chart.target → z ∈ slab T → ∀ c, Second T α (a.take U c) z

def PositiveDefinite (T : ℝ) (U : Tensor) :=
  ∀ (a : Site) (z : Y), z.2 ∈ a.chart.target → z ∈ slab T → (sq (live (a.take U) z)).PosDef

def Forcing (T α : ℝ) (U : Tensor) :=
  ∀ (a : Site) (z : Y), z.2 ∈ a.chart.target → z ∈ slab T → ∀ c, Local T α (a.take U c) z

theorem admissible (k : Fraction α) (r : 0 < T) (h : RegularField T α U) (p : PositiveDefinite T U) :
    Admissible T α U := by
  refine ⟨r,fun a z e m =>
    ⟨fun c => (h a z e m c).smooth.self_of_nhdsWithin m,p a z e m,
      regular_operator k m (h a z e m) ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((continuousAt_snd (p:=z)).eventually
      (a.chart.open_target.mem_nhds e))] with y j l
  exact p a y l j

theorem source_iff (h : Admissible T α U) : h.atlas.Source W ↔ Forcing T α W := by
  constructor
  · intro e a z m l
    exact e _ (h.mem a) z ((localFrame U a).target.mpr m) l
  · rintro g _ ⟨a,rfl⟩ z m l
    exact g a z ((localFrame U a).target.mp m) l

theorem classical_iff (h : Admissible T α U) : h.atlas.RegularSection W ↔ RegularField T α W := by
  constructor
  · intro e a z m l
    have f := e _ (h.mem a) ((localFrame U a).map.symm z) ((localFrame U a).time'.mpr l)
      ((localFrame U a).map.map_target ((localFrame U a).target.mpr m))
    unfold StrongAt at f
    rw [(localFrame U a).map.right_inv ((localFrame U a).target.mpr m)] at f
    exact f
  · rintro g _ ⟨a,rfl⟩ p m l
    exact g a _ ((localFrame U a).target.mp ((localFrame U a).map.map_source l))
      ((localFrame U a).time.mpr m)

end Ricci5.ProductAtlas
