import Ricci5.KummerFrozenSolve
import Ricci5.KummerEndLocalActual

/-! # Solving the exact three-mode constrained equation from zero initial data -/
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

variable (l : ∀ t y, 256 * Mark.scale (f t y) < S)
include l

theorem preserved (h : RegularField T α U) (z : ∀ x, U (0,x) = 0)
    (p : TestZone.Orthogonal S T f F) (e : d.equation F U) :
    TestZone.Orthogonal S T f U :=
  TestZone.effective_zero (Spatial.standard 4) d.fits d.ready (d.record h) z p
    (EndLocal.effective (d.record h) _ d.fits e l)

theorem constrained (h : Forcing T α F) (q : ProductAtlas.Symmetric F)
    (p : TestZone.Orthogonal S T f F) :
    ∃ W : Tensor, ProductAtlas.Symmetric W ∧ (∀ x, W (0,x) = 0) ∧ RegularField T α W ∧
      TestZone.Orthogonal S T f W ∧ d.equation F W := by
  obtain ⟨W,o,z,m,e⟩ := d.solve h q
  exact ⟨W,o,z,m,d.preserved l m z p e,e⟩

theorem projected (h : Forcing T α F) (q : ProductAtlas.Symmetric F) :
    ∃ W : Tensor, ProductAtlas.Symmetric W ∧ (∀ x, W (0,x) = 0) ∧ RegularField T α W ∧
      TestZone.Orthogonal S T f W ∧ d.equation (TestZone.erase d.fits f F) W :=
  d.constrained l (TestZone.admissible d.fits d.ready (d.source h))
    (TestZone.symmetric d.fits d.ready q) (TestZone.annihilate d.fits d.ready (d.source h))

end Strip

end Ricci5.Frozen
