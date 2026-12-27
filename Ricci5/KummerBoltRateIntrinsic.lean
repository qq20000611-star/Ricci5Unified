import Ricci5.KummerBoltRateTest

/-! # Intrinsic radial bounds with two extra powers for the parabolic rates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltRate

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
open Kummer.PeriodFrame (magnitude)
open CapScale (dilate)
open AxialRate (velocity accel)
open CapLimit (place jac Model)
variable {V : ALE.Spin} {x y : E} {p q : C2} {Q r s t u a b M T : ℝ}
   {d : Bool} {F : Fibre} {U : Bool → J → Field} {z : Y}

variable [FlatShape]

structure Decay (V : ALE.Spin) (M : ℝ) (p : C2) (A B C : Fibre) : Prop where
  base : Test V p A (1600*M / span p)
  time : Test V p B (1600*M / span p^3)
  axial : Test V p C (1600*M / span p^3)

theorem Decay.change_chart {A B C : Fibre} (h : p.1 ≠ 0)
    (e : Decay V M (affineChange p) A B C) :
    Decay V M p (assign (jac p) A) (assign (jac p) B) (assign (jac p) C) := by
  have i : span (affineChange p) = span p := by rw [span,radiusSq_change h,span]
  constructor
  · rw [←i]; exact Test.swap h rfl e.base
  · rw [←i]; exact Test.swap h rfl e.time
  rw [←i]; exact Test.swap h rfl e.axial

variable (k : Model V T M U)
include k

theorem here (m : ‖p.1‖ ≤ 1) (a : t < T) (u : ℝ) (d : Bool) :
    Decay V M p (live (U d) (place t u p)) (velocity (U d) (place t u p))
      (accel (U d) (place t u p)) := by
  have e := k.bounds d (z:=place t u p) a (ring m)
    ((CapLimit.lateral_at t u p).trans (recover p))
  have g := pos p
  have b := k.pos
  unfold AxialRate.size at e
  constructor
  · rw [mul_div_assoc]; apply BoltRate.apply k.band k.unit m _ (by positivity)
    intro j
    rw [le_div_iff₀ g,mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by positivity)).trans
       (le_add_of_nonneg_right (by positivity))) g.le) (e j)
  · rw [mul_div_assoc]; apply BoltRate.apply k.band k.unit m _ (by positivity)
    intro j
    rw [le_div_iff₀ (pow_pos g 3),mul_comm,show span p^3=span p*span p^2 by ring,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (abs_nonneg _)).trans
       (le_add_of_nonneg_right (by positivity))) g.le) (e j)
  rw [mul_div_assoc]; apply BoltRate.apply k.band k.unit m _ (by positivity)
  intro j
  rw [le_div_iff₀ (pow_pos g 3),mul_comm,show span p^3=span p*span p^2 by ring,mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) g.le) (e j)

theorem all (a : t < T) (u : ℝ) (d : Bool) (p : C2) :
    Decay V M p (live (U d) (place t u p)) (velocity (U d) (place t u p))
      (accel (U d) (place t u p)) := by
  by_cases m : ‖p.1‖ ≤ 1
  · exact here k m a u d
  have h : p.1 ≠ 0 := by intro h; simp [h] at m
  have l : ‖(affineChange p).1‖ ≤ 1 := by
    change ‖p.1⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (not_le.mp m).le
  rw [k.compatible a u d p h,k.change_time a u d h,k.change_zz a u d h]
  exact (here k l a u (!d)).change_chart h

end Ricci5.BoltRate
