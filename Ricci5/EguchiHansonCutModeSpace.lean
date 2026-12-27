import Ricci5.EguchiHansonCutModeDensity

/-! The normalized test and its computed transverse image are genuine
elements of the same Hilbert space for every positive pair of scales. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet AngularForms.RadialTest
open Ricci5.PeriodMoments.QuaternionFrame
variable {a R b : ℝ}
namespace ShellTests

open Ricci5.Kummer.Radial

def cutField (a R : ℝ) (i : Fin 3) (y : OpenChart) := cut R (distanceR a y) • modeField a i y

theorem cutField_mem (ha : 0<a) (R : ℝ) (i) :
    MemLp (cutField a R i) 2 (chartVol ha) := by
  have m : Continuous (cut R) := continuous_iff_continuousAt.mpr fun r => (cut_deriv R r).continuousAt
  apply (mode_mem ha i).of_le (((m.comp (radius_cont ha)).smul (mode_cont ha i)).aestronglyMeasurable)
  apply ae_of_all
  intro x
  change ‖cutField a R i x‖≤‖modeField a i x‖
  simp only [cutField,cut,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (cutoff_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one _)

theorem error_cont (ha : 0<a) (R : ℝ) :
    Continuous (fun y => errorFactor a R (distanceR a y)) := by
  have g : ∀ y, distanceR a y≠0 := fun y => (ha.trans (distanceR_gt ha y)).ne'
  have c := radius_cont ha
  have d := cutoff_two.differentiable_deriv_two.continuous
  have k : ContDiff ℝ 1 (deriv cutoff) := ContDiff.deriv' (by simpa using! cutoff_two)
  have p := k.continuous_deriv le_rfl
  unfold errorFactor cutD cutDD
  fun_prop (disch:=assumption)

theorem cutResidue_mem (ha : 0<a) (hR : 0<R) (i) :
    MemLp (cutResidue a R i) 2 (chartVol ha) := by
  obtain ⟨C,_,u⟩ := RadialTest.uniform
  apply MemLp.of_le_mul (c:=C/R^2) (mode_mem ha i)
    (((error_cont ha R).smul (mode_cont ha i)).aestronglyMeasurable)
  apply ae_of_all
  intro y
  change ‖cutResidue a R i y‖≤_
  rw [cutResidue,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (u _ _ _ ha (distanceR_gt ha y) hR) (norm_nonneg _)

def trial (ha : 0<a) (R : ℝ) (i : Fin 3) : Fibre ha := (cutField_mem ha R i).toLp _
def residue (ha : 0<a) (hR : 0<R) (i : Fin 3) : Fibre ha := (cutResidue_mem ha hR i).toLp _

theorem trial_rep (ha : 0<a) (R : ℝ) (i) : cutField a R i=ᵐ[chartVol ha] trial ha R i :=
  (cutField_mem ha R i).coeFn_toLp.symm

theorem residue_rep (ha : 0<a) (hR : 0<R) (i) :
    cutResidue a R i=ᵐ[chartVol ha] residue ha hR i :=
  (cutResidue_mem ha hR i).coeFn_toLp.symm

end ShellTests

end Ricci5.EguchiHanson.Link
