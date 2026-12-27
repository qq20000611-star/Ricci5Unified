import Ricci5.KummerRadialSources
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Polar integration for the physical squared radius. The product
Banach space used for the chart has a maximum norm; the quaternion
identification supplies the Euclidean norm which enters the metric. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Quaternion
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric

local notation "ν₄" => (Measure.addHaar : Measure C2)

theorem polar_shell_zero_iff {S : ℝ} (hS : 0<S) (g : ℝ → ℝ)
    (hl : ∀ x≤S, g x=0) (hr : ∀ x, 2*S≤x → g x=0) :
    (∫ p, g (flatNorm p) ∂ν₄)=0 ↔ (∫ x in S..2*S, x*g x)=0 := by
  letI : MeasurableSpace ℍ := borel ℍ
  letI : BorelSpace ℍ := ⟨rfl⟩
  let e := Forms.quat
  let μq := Measure.map e ν₄
  haveI : μq.IsAddHaarMeasure := e.isAddHaarMeasure_map _
  have rad (p : C2) : ‖e p‖^2=flatNorm p := by
    rw [pow_two,←Quaternion.normSq_eq_norm_mul_self]
    exact Forms.quat_norm _
  have im : (∫ p, g (flatNorm p) ∂ν₄)=(∫ q : ℍ, g (‖q‖^2) ∂μq) := by
    rw [show (∫ q : ℍ, g (‖q‖^2) ∂μq)=∫ p, g (‖e p‖^2) ∂ν₄ from
      e.toHomeomorph.measurableEmbedding.integral_map _]
    simp only [rad]
  let m := μq.real (ball (0:ℍ) 1)
  have mp : 0<m := ENNReal.toReal_pos (measure_ball_pos μq (0:ℍ) one_pos).ne'
    (measure_ball_lt_top (μ:=μq)).ne
  have polar : (∫ q : ℍ, g (‖q‖^2) ∂μq)=4*m*(∫ r in Ioi (0:ℝ), r^3*g (r^2)) := by
    have pol := integral_fun_norm_addHaar μq (fun r : ℝ => g (r^2))
    simpa [m,Quaternion.finrank_eq_four,nsmul_eq_mul,smul_eq_mul,mul_assoc] using pol
  have changeR : (∫ x in Ioi (0:ℝ), x*g x)=2*(∫ r in Ioi (0:ℝ), r^3*g (r^2)) := by
    rw [←integral_comp_rpow_Ioi_of_pos (g:=fun x : ℝ => x*g x) (by norm_num : (0:ℝ)<2),←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    norm_num [smul_eq_mul,Real.rpow_two]
    ring
  have trunc : (∫ x in Ioi (0:ℝ), x*g x)=(∫ x in S..2*S, x*g x) := by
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
  rw [im,polar,←trunc,changeR]
  simp [mp.ne']

end Ricci5.Kummer.RadialHodge
