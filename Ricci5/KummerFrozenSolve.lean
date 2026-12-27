import Ricci5.KummerFrozenInvariance

/-! # Existence with zero initial value and a projected forcing on the frozen atlas -/
set_option maxHeartbeats 230000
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

def equation (d : Strip S T α f) (F W : Tensor) :=
  Evolves d.fits T f (F + CapWrite.reaction d.fits f T W) W

theorem solve (h : Forcing T α F) (q : ProductAtlas.Symmetric F) :
    ∃ W : Tensor, ProductAtlas.Symmetric W ∧ (∀ x, W (0,x) = 0) ∧ RegularField T α W ∧ d.equation F W := by
  obtain ⟨V,u⟩ := Equation.solve d.feedback.toFeedback d.fraction d.pos
    (d.atlas.coherent d.compatible) (d.atlas.forcing (d.source_iff.mpr h))
  obtain ⟨W,e,k⟩ := d.equivariant.average d.feedback d.pos u q
  exact ⟨W,e,d.equation_iff.mp k⟩

theorem remove (h : Forcing T α F) (q : ProductAtlas.Symmetric F) :
    ∃ W : Tensor, ProductAtlas.Symmetric W ∧ (∀ x, W (0,x) = 0) ∧ RegularField T α W ∧
      d.equation (TestZone.erase d.fits f F) W := by
  have p : CapRead.Source T S α f F := ⟨d.ready.toThin,d.fits,d.pos,d.fraction,h⟩
  exact d.solve (TestZone.admissible d.fits d.ready p) (TestZone.symmetric d.fits d.ready q)

theorem source (h : Forcing T α F) : CapRead.Source T S α f F :=
  ⟨d.ready.toThin,d.fits,d.pos,d.fraction,h⟩

theorem record (h : RegularField T α U) : CapRead.Regular T S α f U :=
  ⟨d.ready.toThin,d.fits,d.pos,d.fraction,h⟩

end Strip

end Ricci5.Frozen
