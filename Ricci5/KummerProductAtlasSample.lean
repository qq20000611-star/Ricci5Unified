import Ricci5.KummerProductAtlasPull
import Ricci5.KummerSpatialFields
import Ricci5.KummerB4LichAdd
import Ricci5.KummerB4Scalar

/-! # Coordinate probes for covariant tensors and their first variations -/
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

def build (h : Fibre) := form (sq h)

theorem build_unit (h : Fibre) (i j : Ix) : build h (unit i) (unit j) = h (key i j) :=
  entry (sq h) i j

theorem build_sym (h : Fibre) (x y : Space5) : build h x y = build h y x := by
  simpa only [value,eu.symm_apply_apply] using! value_sym h (eu x) (eu y)

def piece (d : J) := build (Pi.single d 1)

def testD (d : J) : Jet Space5 := Jet.const (piece d)
def testB (d : J) (i : Ix) : Jet Space5 :=
  (0,(ContinuousLinearMap.proj i : Space5 →L[ℝ] ℝ).smulRight (piece d),0)

def low (h : Jet Space5) : Jet Space5 := (h.val,h.d,0)
def high (h : Jet Space5) : Jet Space5 := (0,0,h.dd)

theorem split (h : Jet Space5) : h = low h + high h := by
  simp [low,high,Jet.val,Jet.dd,Jet.d]

theorem compose (v : Fibre) : (∑ d, v d • piece d) = build v := by
  apply Spatial.ext
  intro i
  apply Spatial.ext
  intro j
  simp [piece,_root_.sum_apply,_root_.smul_apply,build_unit,Pi.single_apply]

end Ricci5.ProductAtlas
