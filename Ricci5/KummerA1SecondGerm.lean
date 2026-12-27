import Ricci5.KummerA1FixedFrame

/-! # The anchored geodesic second normal jet and its spatial derivative at the origin -/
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

abbrev secondEntry (G : MF Ix) := secondNormal G (sp 0) standard 0 0

theorem second_model (a ε : ℝ) :
    EqOn (secondEntry (slopeMetric a ε))
      (fun z => (-ε) * slopeFactor a (axis z)) past := by
  intro z e
  have h : mat (mm (mm (trp standard) (normalChrist (slopeMetric a ε) (sp 0))) standard) z =
      mat (normalChrist (slopeMetric a ε) (sp 0)) z := by
    rw [mat_mm,mat_mm,mat_tr,standard_mat]
    simp
  have t := congrArg (fun B => B (0:N) (0:N)) h
  simp only [mat_apply] at t
  dsimp only
  rw [secondEntry,secondNormal,Pi.neg_apply,t]
  change -(gamma (slopeMetric a ε) 0 (0:N).succ (0:N).succ (pin z.1 (sp 0 z))) = _
  rw [slopeMetric,shear_second (cross_zero _ _ _ _ _),cross_dx _ (slope_smooth _) _ _ _ _ e,
    ite_eq_left rfl,neg_mul]
  rfl

theorem second_smooth (a ε : ℝ) : Smooth past (secondEntry (slopeMetric a ε)) := by
  have k : Smooth past (slopeFactor a ∘ axis) := fun z e =>
    (slope_smooth _ (axis z) e).comp z axis_smooth.contDiffAt
  exact ((Smooth.const _ (-ε)).mul k).congr (second_model a ε).symm

theorem second_center (a ε : ℝ) :
    EqOn (X 0 (secondEntry (slopeMetric a ε)) ∘ center)
      (fun z => -ε * seconds ((1+a)/2) z) past := by
  intro z e
  have w : center z ∈ past := e
  have k : Smooth past (kernel (1+a) ∘ axis) := fun y v =>
    ((kernel_hom _).smooth (axis y) v).comp y axis_smooth.contDiffAt
  have t : EqOn (secondEntry (slopeMetric a ε)) (fun y =>
      -ε * ((kernel (1+a) ∘ axis) * sp 0) y) past := by
    intro y v
    simp only [second_model _ _ v,slopeFactor,Pi.mul_apply,Pi.mul_apply,Function.comp_apply,sp_axis]
  change X 0 (secondEntry (slopeMetric a ε)) (center z) = -ε * seconds ((1+a)/2) z
  rw [X,pd_congr t _ w,(k.mul (smooth_sp _ 0)).pscale _ _ w,
    k.pmul (smooth_sp _ 0) _ w,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,pd_sp,
    ←seconds_width _ e]
  simp [unit,sp,axis,center,pin,AxisHeat.e,axisPt,kernel,ball_zero,width]

end Sharp

end Ricci5.Kummer.AxisChart
