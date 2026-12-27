import Ricci5.KummerProductAtlasElliptic
import Ricci5.KummerProductAtlasOutput

/-! # Raising indices of the frozen metric -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

open AtlasHeat Parametrix
variable {g l : Jet Space5} {b : Sharp Space5} {x y : Space5}
  {U W : J → Field} {T α t : ℝ} {z : Y} {i j k : Ix} {c d : J}

def raise (U : J → Field) (z : Y) := sharp (sq (live U z))
def operator (U : J → Field) := coefficients (layer U) (raise U)

@[simp] theorem layer_base (U : J → Field) (z : Y) : (layer U z).val = build (live U z) := by
  simp [layer,spatial,Jet.val,field]

theorem layer_metric (s : ∀ c, Smooth T (U c) z) (a : (sq (live U z)).PosDef) :
    (layer U z).Metric (raise U z) := by
  refine ⟨layer_sym s,?_,?_,?_⟩ <;> rw [layer_base]
  · exact Spatial.positive a
  · exact (dual a).2
  · exact (dual a).1

theorem principal_matrix (U : J → Field) (z : Y) (i j : Ix) :
    (operator U).A i j z = (sq (live U z))⁻¹ j i := by
  change sharp _ (ContinuousLinearMap.proj i) j = _
  rw [sharp_apply]
  simp [unit,Pi.single_apply]

end Ricci5.ProductAtlas
