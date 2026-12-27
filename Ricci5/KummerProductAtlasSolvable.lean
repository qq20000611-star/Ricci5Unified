import Ricci5.KummerProductAtlasActHeat
import Ricci5.KummerSliceHeatBoundary

/-! # The heat equation with linear feedback in the natural product coordinates -/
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

open SliceHeat
variable {F : Tensor} {g : G} {R : Tensor → Tensor}

theorem strong_iff (h : Admissible T α U) (k : Fraction α) :
    Strong h.atlas.atlas W ↔ RegularField T α W := by
  rw [←classical_iff h]
  constructor
  · intro e a j p l m
    let L := ContinuousLinearEquiv.refl ℝ E
    exact a.strong_back L k
      (e _ (h.atlas.adjusted L j) _ l ((a.source_adjust L).mpr m))
  rintro e _ ⟨a,j,L,rfl⟩ p l m c
  rw [a.view_adjust,a.map_adjust]
  apply Second.comp (g:=L.symm) k L.symm.contDiff.contDiffAt
  rw [change_inv]
  exact e _ j _ l ((a.source_adjust L).mp m) c

theorem equation_iff (h : Admissible T α U) (k : Fraction α) :
    Equation h.atlas.atlas R F W ↔
      (∀ x, W (0,x) = 0) ∧ RegularField T α W ∧ Evolves T U (F + R W) W := by
  constructor
  · intro e
    exact ⟨e.zero,(solves_iff h).mp (h.atlas.from_atlas e.solution e.strong k)⟩
  rintro ⟨z,s,t⟩
  have d := (solves_iff h).mpr ⟨s,t⟩
  refine ⟨(strong_iff h k).mpr s,z,?_⟩
  rintro _ ⟨a,j,L,rfl⟩ p l m
  have b := (a.source_adjust L).mp m
  rw [a.op_adjust L (h.atlas.classical d.regular j l b)]
  exact d.equation a j _ l b

end Ricci5.ProductAtlas
