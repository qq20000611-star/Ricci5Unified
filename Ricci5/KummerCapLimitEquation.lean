import Ricci5.KummerCapLimitGerms

/-! # Intrinsic form of the ancient system in the five-dimensional affine frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLimit

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height stack)
open AxialRate (velocity accel first)
open Reframe (lift)
variable {U : Bool → J → Field} {F : J → Field} {x : E} {z : Y} {p₁ q : C2}
    {t r s u T M : ℝ} {V : ALE.Spin} {j : J} {d : Bool}

open Kummer.Residual EguchiHanson
open HeatGauge (eu)
open Spatial (standard)
open BoltFrame (encode)
variable {m n y : Space4} {w₁ w₂ : Space Space4}

namespace Model
variable [FlatShape] (k : Model V T M U)
include k

theorem slice (a : t < T) (d : Bool) (j : J) (x : E) :
    ContDiffAt ℝ 2 (AtlasHeat.slice (U d j) t) x :=
  (k.regular (z:=(t,x)) a d j).space

theorem smooth (a : z.1 < T) (d : Bool) (j : J) : Smooth 1 (U d j) z :=
  ⟨(k.regular a d j).space,(k.regular a d j).time.differentiableWithinAt⟩

theorem heat (a : z.1 < T) (d : Bool) :
    velocity (U d) z =
      diffused (Heart.state V z).1 (Heart.state V z).2 (layer (U d) z) := by
  let G : Geometry := fun _ => (Heart.state V z).1
  let B : Raises := fun _ => (Heart.state V z).2
  funext j
  change Puncture.tempo (U d j) z = row (G z) (B z) j (layer (U d) z)
  rw [ProductAtlas.split (layer (U d) z),map_add,higher_terms G B (k.smooth a d),
      lower_terms G B (k.smooth a d),add_comm]
  exact sub_eq_zero.mp (by rw [←sub_sub]; exact k.equation a d j)

theorem act (a : z.1 < T) (d : Bool) (x y : E) :
    value (velocity (U d) z) x y =
      lich (standard 5) (Heart.state V z).1 (Heart.state V z).2 (layer (U d) z)
        (eu.symm x) (eu.symm y) := by
  rw [k.heat a d,value_lap (layer_sym (k.smooth a d))]

end Model

end Ricci5.CapLimit
