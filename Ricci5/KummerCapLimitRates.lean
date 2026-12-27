import Ricci5.KummerCapLimitModel

/-! # Tensor-valued first and second derivatives along the fixed axis -/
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

namespace Model
variable [FlatShape] (k : Model V T M U)
include k

theorem band : Mark.Band V := Mark.allowed k.direction
theorem unit : PeriodFrame.magnitude V = 1 := k.direction.1
theorem area : PeriodFrame.magnitude V = (1:ℝ)^2 := by rw [one_pow,k.unit]

theorem dt (a : t < T) (u : ℝ) (d : Bool) (q : C2) :
    HasDerivAt (fun v => live (U d) (place v u q)) (velocity (U d) (place t u q)) t :=
  hasDerivAt_pi.mpr fun j => (k.regular (z:=place t u q) a d j).time.hasDerivAt

theorem dz (a : t < T) (u : ℝ) (d : Bool) (q : C2) :
    HasDerivAt (fun v => live (U d) (place t v q)) (first (U d) (place t u q)) u :=
  hasDerivAt_pi.mpr fun j => CapRead.vertical_rate
    ((k.regular (z:=place t u q) a d j).space.differentiableAt (by simp))

theorem dzz (a : t < T) (u : ℝ) (d : Bool) (q : C2) :
    HasDerivAt (fun v => first (U d) (place t v q)) (accel (U d) (place t u q)) u :=
  hasDerivAt_pi.mpr fun j => CapRead.vertical_rate (F:=ds 0 (U d j))
    (dx_diff (k.regular (z:=place t u q) a d j).space 0)

end Model

end Ricci5.CapLimit
