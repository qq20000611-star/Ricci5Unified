import Ricci5.KummerProductAtlasLayer
import Ricci5.KummerProductAtlasHigh

/-! # The heat coefficients extracted from the metric jet -/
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

abbrev Geometry := Y → Jet Space5
abbrev Raises := Y → Sharp Space5

def row (g : Jet Space5) (b : Sharp Space5) (c : J) :=
  gLap g b (unit c.val.1) (unit c.val.2)

def coefficients (G : Geometry) (B : Raises) : Coeff J where
  A i j z := B z ((standard 5).l i) j
  B c d i z := row (G z) (B z) c (testB d i)
  D c d z := row (G z) (B z) c (testD d)

variable (G : Geometry) (B : Raises) (s : ∀ c, Smooth T (U c) z)
include s

theorem lower_terms (c : J) :
    row (G z) (B z) c (low (layer U z)) =
      ∑ d, (coefficients G B).contract c d (U d) z := by
  rw [layer_low s]
  simp only [lower,map_sum,map_add,map_smul,smul_eq_mul,Coeff.contract,coefficients,live,
    mul_comm]

theorem higher_terms (c : J) :
    row (G z) (B z) c (high (layer U z)) =
      ∑ i, ∑ j, (coefficients G B).A i j z * ds i (ds j (U c)) z := by
  rw [row,high_sum]
  simp only [layer_dd s,build_unit,key_of]
  rfl

theorem heat_coeff (c : J) :
    (coefficients G B).act T U c z =
      rate T (U c) z - row (G z) (B z) c (layer U z) := by
  rw [split (layer U z),map_add,higher_terms G B s,lower_terms G B s,add_comm,←sub_sub]
  rfl

end Ricci5.ProductAtlas
