import Ricci5.KummerRadialIntegration
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Integrating with the actual Euclidean four-dimensional Lebesgue
measure fixes the coefficient in the Kummer volume defect. -/
noncomputable section
open Set Metric MeasureTheory
namespace Ricci5.Kummer.CapVolume
open Hopf Radial RadialHodge

abbrev EuclideanFour := EuclideanSpace ℝ (Fin 4)

theorem norm_sq (v : Source) : ‖(WithLp.toLp 2 v : EuclideanFour)‖^2=mass v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [mass,Fin.sum_univ_four,Real.norm_eq_abs,sq_abs,add_assoc]

theorem euclidean_ball_mass : volume.real (ball (0:EuclideanFour) 1)=Real.pi^2/2 := by
  rw [Measure.real,InnerProductSpace.volume_ball_of_dim_even (k:=2) (by simp)]
  norm_num [ENNReal.toReal_ofReal]
  positivity

theorem radial_integral (S : ℝ) (hS : 0<S) (g : ℝ → ℝ) (hg : Continuous g)
    (hl : ∀ x≤S, g x=0) (hr : ∀ x, 2*S≤x → g x=0) :
    (∫ v : Source, g (mass v))=Real.pi^2*(∫ x in S..2*S, x*g x) := by
  have push : (∫ v : Source, g (mass v))=∫ q : EuclideanFour, g (‖q‖^2) := by
    calc
      _ = ∫ v : Source, g (‖(WithLp.toLp 2 v : EuclideanFour)‖^2) := by simp only [norm_sq]
      _ = ∫ q : EuclideanFour, g (‖q‖^2) ∂(volume.map (WithLp.toLp 2 : Source → EuclideanFour)) :=
        (integral_map (PiLp.volume_preserving_toLp (Fin 4)).measurable.aemeasurable
          (hg.comp (continuous_norm.pow 2)).aestronglyMeasurable).symm
      _ = _ := by rw [(PiLp.volume_preserving_toLp (Fin 4)).map_eq]
  have polar : (∫ q : EuclideanFour, g (‖q‖^2))=4*(Real.pi^2/2)*(∫ r in Ioi (0:ℝ), r^3*g (r^2)) := by
    simpa [euclidean_ball_mass,nsmul_eq_mul,smul_eq_mul,mul_assoc] using
      integral_fun_norm_addHaar (volume : Measure EuclideanFour) (fun r : ℝ => g (r^2))
  have jac : (∫ x in Ioi (0:ℝ), x*g x)=2*(∫ r in Ioi (0:ℝ), r^3*g (r^2)) := by
    rw [←integral_comp_rpow_Ioi_of_pos (g:=fun x : ℝ => x*g x) (by norm_num : (0:ℝ)<2),←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    norm_num [smul_eq_mul,Real.rpow_two]
    ring
  have tr : (∫ x in Ioi (0:ℝ), x*g x)=(∫ x in S..2*S, x*g x) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
    · simp [hl x ((le_of_not_gt hx).trans hS.le)]
    · by_cases h : x≤S
      · simp [hl x h]
      have h' : 2*S≤x := by
        by_contra! lt
        exact hx ⟨lt_of_not_ge h,lt.le⟩
      simp [hr x h']
  rw [push,polar,←tr,jac]
  ring

theorem cap_integral (a : ℝ) {S : ℝ} (hS : 0<S) :
    (∫ v : Source, density a S (mass v)-1)= -(Real.pi^2*a^4)/2 := by
  have h := radial_integral S hS (fun x => density a S x-1) ((density_smooth a hS).continuous.sub continuous_const)
    (fun x hx => by simp [density_one_inner hS hx]) (fun x hx => by simp [density_one_outer hS hx])
  rw [h,integrated_defect a hS]
  ring

end Ricci5.Kummer.CapVolume
