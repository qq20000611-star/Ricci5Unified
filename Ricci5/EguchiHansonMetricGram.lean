import Ricci5.EguchiHansonModeSpace

/-! Identification of the normalized metric Gram matrix for the
rotating modes with the radial matrix. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments

open Ricci5.PeriodMoments

theorem mode_product (d e : RadialCutoff a) (i j : Fin 3) (x : OpenChart) :
    ⟪testMode a d i x,testMode a e j x⟫ =
      d.val (distanceR a x)*e.val (distanceR a x)*((a^4)⁻¹*
        ⟪mode i (periodQuaternion a (distanceR a x)),mode j (periodQuaternion a (distanceR a x))⟫) := by
  simp only [testMode,real_inner_smul_left,real_inner_smul_right,modeField,rotatedMode_inner,distanceR]
  simp only [←inv_pow]
  ring

theorem testLp_pair (ha : 0<a) (d e : RadialCutoff a) (i j : Fin 3) :
    ⟪testLp ha d i,testLp ha e j⟫ =
      ∫ r in Ioi a, d.val r*e.val r*(if i=j then radialEnergy a r else 0) := by
  have m : Measurable radialJacobian := by unfold radialJacobian; fun_prop
  let f := fun r => d.val r*e.val r*((a^4)⁻¹*
    ⟪mode i (periodQuaternion a r),mode j (periodQuaternion a r)⟫)
  have eq : (fun y => ⟪testLp ha d i (toOpen ha y),testLp ha e j (toOpen ha y)⟫)
      =ᵐ[metricEndVolume a a] (fun y => f y.1) := by
    filter_upwards [ae_of_ae_map (toOpen_meas ha).aemeasurable (testLp_eq ha d i),
      ae_of_ae_map (toOpen_meas ha).aemeasurable (testLp_eq ha e j),ae_box ha] with y hd he h
    rw [hd,he,mode_product,distanceR_pull ha h]
  rw [metric_inner ha,integral_congr_ae eq,endVolume_eq ha le_rfl,endMeasure,
    integral_withDensity_eq_integral_toReal_smul m (ae_of_all _ (fun y => ENNReal.ofReal_lt_top))]
  let g := fun r : ℝ => (Real.pi^2*r^3)*f r
  have r : (fun y : EulerShell => (radialJacobian y).toReal • f y.1)=ᵐ[tailBase a]
      fun y => g y.1 := by
    have l : ∀ᵐ y ∂tailBase a, a<y.1 :=
      (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioi a)) (ν:=angularLaw)).ae
        (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
    filter_upwards [l] with y p
    have h := ha.trans p
    rw [radialJacobian,ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [integral_congr_ae r,tailBase,integral_fun_fst (μ:=volume.restrict (Ioi a))
    (ν:=angularLaw) g,probReal_univ,one_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [←radial_pairing ha hx i j,linkVolume_eq ha hx]
  unfold g f
  ring

theorem testLp_matrix (ha : 0<a) (d e : RadialCutoff a) :
    pairingMatrix (testLp ha d) (testLp ha e)=
      radialModelMass a (fun r => d.val r*e.val r) • (1 : PeriodMatrix) := by
  ext i j
  change ⟪testLp ha d i,testLp ha e j⟫ = _
  rw [testLp_pair ha]
  by_cases h : i=j <;> simp [h,radialModelMass]

theorem testLp_total (ha : 0<a) :
    pairingMatrix (testLp ha (.one a)) (testLp ha (.one a))=Real.pi^2 • (1 : PeriodMatrix) := by
  rw [testLp_matrix]
  simp only [RadialCutoff.one,one_mul,radialModelMass_one ha]

end Ricci5.EguchiHanson.Link
