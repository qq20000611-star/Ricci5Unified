import Ricci5.KummerCapLimitRates

/-! # Compatibility of the time derivative and both axial derivatives -/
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

theorem change_time (a : t < T) (u : ℝ) (d : Bool) (h : q.1 ≠ 0) :
    velocity (U d) (place t u q) =
      assign (jac q) (velocity (U (!d)) (place t u (affineChange q))) := by
  have l := (assign (jac q)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (k.dt a u (!d) (affineChange q))
  refine (k.dt a u d q).unique (l.congr_of_eventuallyEq ?_)
  filter_upwards [gt_mem_nhds a] with v m using k.compatible m u d q h

theorem change_z (a : t < T) (u : ℝ) (d : Bool) (h : q.1 ≠ 0) :
    first (U d) (place t u q) =
      assign (jac q) (first (U (!d)) (place t u (affineChange q))) := by
  have l := (assign (jac q)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
    (k.dz a u (!d) (affineChange q))
  exact (k.dz a u d q).unique (l.congr_of_eventuallyEq
    (Eventually.of_forall fun v => k.compatible a v d q h))

theorem change_zz (a : t < T) (u : ℝ) (d : Bool) (h : q.1 ≠ 0) :
    accel (U d) (place t u q) =
      assign (jac q) (accel (U (!d)) (place t u (affineChange q))) := by
  have l := (assign (jac q)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
    (k.dzz a u (!d) (affineChange q))
  exact (k.dzz a u d q).unique (l.congr_of_eventuallyEq
    (Eventually.of_forall fun v => k.change_z a v d h))

end Model

end Ricci5.CapLimit
