import Ricci5.KummerA1Affine

/-! # The unavoidable difference of first normal gauge jets -/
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

theorem spin_mixed (a ε : ℝ) (e : z ∈ past) : X 0 (Dt (spin a ε)) z = 0 := by
  have k : EqOn (X 0 (spin a ε)) (fun _ => 0) past := fun _ m => spin_space _ _ m
  exact ((spin_smooth a ε).swap _ _ e).trans ((pd_congr k none e).trans (by rw [pd_constant]))

theorem FirstData.jet_difference (h : FirstData (cyl S 0 L) (skewMetric a ε) Z A)
    (e : z ∈ cyl S 0 L) :
    mat (W₁ Z A) (AxisChart.axis z) - mat (W₁ Z A) (center z) =
      (sp 0 z * (ε/2*(1+a/2)*seconds (a/2) z)) •
        ((mat A (center z))ᵀ * wheel * mat A (center z)) := by
  have l : cyl S 0 L ⊆ past := fun _ v => v.1.2
  have s : Smooth (cyl S 0 L) (Dt (spin a ε)) := ((spin_smooth _ _).partial _).restrict l
  apply Matrix.ext
  intro i j
  have u := rotated_smooth h.frame i j
  have g : EqOn (X 0 (Dt (spin a ε) * rotated A i j)) (fun _ => 0) (cyl S 0 L) := by
    intro y v
    have o : X 0 (rotated A i j) y = 0 :=
      congrArg (fun B => B i j) (wheel_parallel h.frame (h.skew l) v)
    refine (s.pmul u _ v).trans ?_
    change X 0 (Dt (spin a ε)) y * _ + _ * X 0 (rotated A i j) y = 0
    rw [spin_mixed _ _ (l v),o,zero_mul,mul_zero,zero_add]
  have t := affine_trace (h.form_smooth i j) (s.mul u) (fun _ v => h.gauge_dx l v i j) g e
  rw [Pi.mul_apply,spin_time _ _ (l (center_in e)), ←mul_assoc] at t
  exact t

end Sharp

end Ricci5.Kummer.AxisChart
