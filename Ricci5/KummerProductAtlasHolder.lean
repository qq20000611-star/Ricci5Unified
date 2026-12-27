import Ricci5.KummerProductAtlasLinear

/-! # Hölder regularity of the full metric jet and the inverse -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

open AtlasHeat Parametrix
variable {g l : Jet Space5} {b : Sharp Space5} {x y : Space5}
  {U W : J → Field} {T α t : ℝ} {z : Y} {i j : Ix} {c d : J}

theorem layer_d (s : ∀ c, Smooth T (U c) z) (i : Ix) :
    (layer U z).d (unit i) = build (fun c => ds i (U c) z) := by
  rw [←show (low (layer U z)).d = (layer U z).d from rfl,layer_low s,lower_d]

variable (k : Fraction α) (m : z ∈ slab T) (h : ∀ c, Second T α (U c) z)
include k m h

theorem mild_layer : Mild T α (layer U) z := by
  have s : ∀ᶠ y in 𝓝[slab T] z, ∀ c, Smooth T (U c) y :=
    eventually_all.mpr fun c => (h c).smooth
  change Mild _ _ (fun y => ((layer U y).val,(layer U y).d,(layer U y).dd)) _
  refine Mild.prod ?_ (Mild.prod ?_ ?_)
  · simp only [layer_base]
    exact mild_build k (fun c => (h c).value.zero)
  · apply Mild.linear (standard 5)
    intro i
    exact (mild_build (M:=fun y c => ds i (U c) y) k (fun c =>
      (h c).value.one i)).congr m (s.mono fun y p => (layer_d p i).symm)
  · apply Mild.linear (standard 5)
    intro i
    apply Mild.linear (standard 5)
    intro j
    exact (mild_build (M:=fun y c => ds i (ds j (U c)) y) k (fun c =>
      ((h c).space j).one i)).congr m (s.mono fun y p => (layer_dd p i j).symm)

theorem mild_raise (p : ∀ᶠ y in 𝓝[slab T] z, (sq (live U y)).PosDef) :
    Mild T α (raise U) z := by
  have a := mild_build (M:=live U) k fun c => (h c).value.zero
  have e : (sq (live U z)).PosDef := p.self_of_nhdsWithin m
  exact (a.comp ((dual e).smooth 1)).congr m
    (p.mono fun _ h => (dual h).inverse)

end Ricci5.ProductAtlas
