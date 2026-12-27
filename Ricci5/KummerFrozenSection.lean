import Ricci5.KummerFrozenAtlas

/-! # The strong domain and the forcing class are independent of the freezing procedure -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Frozen

open Kummer Kummer.AxisHeat Kummer.Residual
open ProductAtlas AtlasHeat Parametrix
open HeatGauge (eu)
open ALE (Spin)
open Collar (Fits)
open BaseMetric (period reference lateral height)
variable [FlatShape] {T S α t : ℝ} {v : Spin} {x : E} {u : Space5} {z : Y}
  {a b : Site} {U W F : Tensor} {f : BaseMetric.Path}

open SliceHeat
variable {s : Fits S} {p : ℝ × FiveManifold} {R : Tensor → Tensor} {g : G}

namespace Strip
variable (d : Strip S T α f)
include d

theorem source_iff : d.atlas.Source F ↔ Forcing T α F := by
  constructor
  · intro e a z m l
    exact e _ (d.mem a) z ((d.frame a).target.mpr m) l
  · rintro g _ ⟨a,rfl⟩ z m l
    exact g a z ((d.frame a).target.mp m) l

theorem classical_iff : d.atlas.RegularSection W ↔ RegularField T α W := by
  constructor
  · intro e a z m l
    have j := e _ (d.mem a) ((d.frame a).map.symm z) ((d.frame a).time'.mpr l)
      ((d.frame a).map.map_target ((d.frame a).target.mpr m))
    unfold StrongAt at j
    rw [(d.frame a).map.right_inv ((d.frame a).target.mpr m)] at j
    exact j
  · rintro g _ ⟨a,rfl⟩ p m l
    exact g a _ ((d.frame a).target.mp ((d.frame a).map.map_source l)) ((d.frame a).time.mpr m)

theorem strong_iff : Strong d.atlas.atlas W ↔ RegularField T α W := by
  rw [←d.classical_iff]
  constructor
  · intro e a j p l m
    let L := ContinuousLinearEquiv.refl ℝ E
    exact a.strong_back L d.fraction
      (e _ (d.atlas.adjusted L j) _ l ((a.source_adjust L).mpr m))
  rintro e _ ⟨a,j,L,rfl⟩ p l m c
  rw [a.view_adjust,a.map_adjust]
  apply Second.comp (g:=L.symm) d.fraction L.symm.contDiff.contDiffAt
  rw [change_inv]
  exact e _ j _ l ((a.source_adjust L).mp m) c

end Strip

end Ricci5.Frozen
