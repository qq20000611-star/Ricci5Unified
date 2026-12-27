import Ricci5.KummerA1Rotation

/-! # The normal metric and the parallel generator for each test metric -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

open scoped Matrix
variable {F H Z : Scalar} {G : MF Ix} {A M P Q : MF N} {D : Set Y} {a d r c ε S T L : ℝ}
  {i j l : N} {b : Ix} {z y : Y} {W : VF Ix} {φ : Position}

theorem shear_normal (F Z : Scalar) (z : Y) : mat (normalMetric (shear F) Z) z = 1 := by
  ext i j
  simp [normalMetric,normalBlock,atZ,Matrix.one_apply]

theorem shear_density (F : Scalar) : density (shear F) = fun _ => 1 := by
  funext z
  simp [density,root,shear,off]

theorem skew_generator (e : z ∈ past) (u : X 0 Z z = 1) :
    mat (generator (skewMetric a ε) Z) z = mat (angular a ε) z := by
  have s : skewFactor a (pin z.1 (Z z)) = seconds (1+a/2) z := by
    rw [skew_axis,←show width z^(2+a) = seconds (1+a/2) z by
      rw [seconds_width _ e,show (2+a)/2=1+a/2 by ring]]
    rfl
  apply Matrix.ext
  intro i j
  change -(X 0 Z z) * gamma (skewMetric a ε) i.succ 0 j.succ (pin z.1 (Z z)) =
    spin a ε z * wheel i j
  rw [u,skewMetric,shear_connection (cross_zero _ _ _ _ _),
    cross_dx _ (skew_smooth _) _ _ _ _ e,cross_dx _ (skew_smooth _) _ _ _ _ e,s,
    spin,scaledField,wheel,Matrix.of_apply]
  simp only [ite_and]
  split_ifs <;> ring

theorem slope_generator (Z : Scalar) (e : z ∈ past) :
    mat (generator (slopeMetric a ε) Z) z = 0 := by
  apply Matrix.ext
  intro i j
  change -(X 0 Z z) * gamma (slopeMetric a ε) i.succ 0 j.succ (pin z.1 (Z z)) = 0
  rw [slopeMetric,shear_connection (cross_zero _ _ _ _ _),
    cross_dx _ (slope_smooth _) _ _ _ _ e,cross_dx _ (slope_smooth _) _ _ _ _ e]
  split_ifs <;> ring

end Sharp

end Ricci5.Kummer.AxisChart
