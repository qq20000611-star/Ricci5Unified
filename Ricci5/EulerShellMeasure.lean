import Ricci5.MaterialShellChart
import Mathlib.MeasureTheory.Integral.Prod

/-! The concrete angular probability law and the normalized physical measure in a
rescaled regular Euler chart of the Eguchi–Hanson metric. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
namespace Ricci5.EguchiHanson.PeriodForm
open Ricci5.PeriodMoments Ricci5.PeriodMoments.QuaternionFrame

abbrev EulerAngles := ℝ × ℝ × ℝ
abbrev polarBase := volume.restrict (Ioc (0:ℝ) Real.pi)
abbrev azimuthBase := volume.restrict (Ioc (0:ℝ) (2*Real.pi))
abbrev angularBase := polarBase.prod (azimuthBase.prod azimuthBase)

def polarWeight (θ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.sin θ/2)
def azimuthWeight (_ : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((2*Real.pi)⁻¹)
def polarLaw := polarBase.withDensity polarWeight
def azimuthLaw := azimuthBase.withDensity azimuthWeight
def angularLaw : Measure EulerAngles := polarLaw.prod (azimuthLaw.prod azimuthLaw)

private theorem interval_probability {a b : ℝ} (f : ℝ → ℝ) (hi : IntegrableOn f (Ioc a b))
    (hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] f) (hm : ∫ x in Ioc a b, f x = 1) :
    IsProbabilityMeasure ((volume.restrict (Ioc a b)).withDensity (fun x => ENNReal.ofReal (f x))) := by
  apply isProbabilityMeasure_iff.mpr
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,← ofReal_integral_eq_lintegral_ofReal hi hn,hm]
  norm_num

instance : IsProbabilityMeasure polarLaw := by
  apply interval_probability (fun θ => Real.sin θ/2)
  · exact (Real.continuous_sin.div_const 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with θ hθ
    exact div_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le,hθ.2⟩) (by norm_num)
  · rw [← intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_div,integral_sin]
    norm_num

instance : IsProbabilityMeasure azimuthLaw := by
  apply interval_probability (fun _ => (2*Real.pi)⁻¹)
  · exact continuous_const.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact .of_forall fun _ => by change 0 ≤ (2*Real.pi)⁻¹; positivity
  · rw [← intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*Real.pi),intervalIntegral.integral_const]
    simp only [smul_eq_mul,sub_zero]
    exact mul_inv_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero)

instance : IsProbabilityMeasure angularLaw := by unfold angularLaw; infer_instance

private theorem meas_polar : Measurable polarWeight := by unfold polarWeight; fun_prop
private theorem meas_az : Measurable azimuthWeight := measurable_const

def angularWeight (y : EulerAngles) := polarWeight y.1*(azimuthWeight y.2.1*azimuthWeight y.2.2)

private theorem meas_angular : Measurable angularWeight :=
  (meas_polar.comp measurable_fst).mul ((meas_az.comp (measurable_fst.comp measurable_snd)).mul
    (meas_az.comp (measurable_snd.comp measurable_snd)))

theorem angularLaw_density : angularLaw = angularBase.withDensity angularWeight := by
  unfold angularLaw polarLaw azimuthLaw angularWeight
  rw [prod_withDensity meas_az meas_az,prod_withDensity meas_polar _]
  exact (meas_az.comp measurable_fst).mul (meas_az.comp measurable_snd)

abbrev EulerShell := ℝ × EulerAngles
abbrev eulerBase := unitRadialMeasure.prod angularBase

/-- Density relative to ds dθ dφ dψ, after r=a*s and the a⁻⁴ normalization. -/
def scaledDensity (a : ℝ) (y : EulerShell) : ℝ :=
  (a^4)⁻¹ * Real.sqrt (metric a ![a*y.1,y.2.1,y.2.2.1,y.2.2.2]).det * a

def scaledVolume (a : ℝ) : Measure EulerShell := eulerBase.withDensity (fun y => ENNReal.ofReal (scaledDensity a y))

theorem scaledDensity_eq {a : ℝ} (ha : 0<a) (y : EulerShell) (hs : 1<y.1)
    (hθ : y.2.1 ∈ Icc 0 Real.pi) :
    scaledDensity a y = (Real.sin y.2.1/2)*((2*Real.pi)⁻¹*(2*Real.pi)⁻¹)*(Real.pi^2*y.1^3) := by
  have hr : a<a*y.1 := by nlinarith
  unfold scaledDensity
  rw [volume_density ha _ hr hθ]
  change (a^4)⁻¹*((a*y.1)^3*Real.sin y.2.1/8)*a = _
  field_simp [ha.ne',Real.pi_ne_zero]
  ring

theorem scaledVolume_density {a : ℝ} (ha : 0<a) :
    scaledVolume a = (unitShellMeasure angularLaw).withDensity (fun y => ENNReal.ofReal (Real.pi^2*y.1^3)) := by
  have hrad : ∀ᵐ y ∂eulerBase, y.1 ∈ Ioc (2:ℝ) 3 :=
    (Measure.quasiMeasurePreserving_fst (μ := unitRadialMeasure) (ν := angularBase)).ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc)
  have hpolar : ∀ᵐ y ∂angularBase, y.1 ∈ Ioc 0 Real.pi :=
    (Measure.quasiMeasurePreserving_fst (μ := polarBase) (ν := azimuthBase.prod azimuthBase)).ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc)
  have hangle : ∀ᵐ y ∂eulerBase, y.2.1 ∈ Ioc 0 Real.pi :=
    (Measure.quasiMeasurePreserving_snd (μ := unitRadialMeasure) (ν := angularBase)).ae hpolar
  unfold scaledVolume unitShellMeasure
  have hm : Measurable (fun y : EulerShell => angularWeight y.2) := meas_angular.comp measurable_snd
  have hj : Measurable (fun y : EulerShell => ENNReal.ofReal (Real.pi^2*y.1^3)) := by fun_prop
  rw [angularLaw_density,prod_withDensity_right meas_angular,← withDensity_mul _ hm hj]
  apply withDensity_congr_ae
  filter_upwards [hrad,hangle] with y hs hθ
  have hθ' : y.2.1 ∈ Icc 0 Real.pi := ⟨hθ.1.le,hθ.2⟩
  have hsin := Real.sin_nonneg_of_mem_Icc hθ'
  have ha' : 0 ≤ (2*Real.pi)⁻¹ := by positivity
  rw [scaledDensity_eq ha y (by linarith [hs.1]) hθ']
  simp only [Pi.mul_apply,angularWeight,polarWeight,azimuthWeight,
    ENNReal.ofReal_mul (show 0 ≤ Real.sin y.2.1/2*((2*Real.pi)⁻¹*(2*Real.pi)⁻¹) by positivity),
    ENNReal.ofReal_mul (show 0 ≤ Real.sin y.2.1/2 by positivity),ENNReal.ofReal_mul ha']

/-- The shell comparison chart is instantiated for the normalized model volume
computed from the original metric determinant. -/
def eulerShellChart {a : ℝ} (ha : 0<a) :
    Ricci5.PeriodMoments.MeasuredShell (unitShellMeasure angularLaw) (scaledVolume a) univ where
  coord := id
  measurable := measurable_id
  density y := (Real.pi^2*y.1^3).toNNReal
  measurable_density := by fun_prop
  volume := by rw [Measure.restrict_univ,Measure.map_id]; exact scaledVolume_density ha

/-- Actual orthonormal-frame components of the period tensors at the physical
radius r=a*s, paired using the volume obtained from the metric determinant. -/
def eulerMode (a : ℝ) (i : Fin 3) (y : EulerShell) : Columns :=
  mode i (periodQuaternion a (a*y.1))

theorem eulerMode_material {a : ℝ} (ha : 0<a) (i : Fin 3) :
    ∀ᵐ y ∂unitShellMeasure angularLaw,
      Real.sqrt ((eulerShellChart ha).density y) • eulerMode a i y = unitShellField angularLaw i y := by
  have hrad : ∀ᵐ y ∂unitShellMeasure angularLaw, y.1 ∈ Ioc (2:ℝ) 3 :=
    (Measure.quasiMeasurePreserving_fst (μ := unitRadialMeasure) (ν := angularLaw)).ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc)
  filter_upwards [hrad, unitShellField_ae angularLaw i] with y hy hu
  have hs : 0<y.1 := by linarith [hy.1]
  have he : a/(a*y.1) = 1/y.1 := by field_simp [ha.ne',hs.ne']
  rw [hu]
  change Real.sqrt ((Real.pi^2*y.1^3).toNNReal : ℝ) • _ = _
  rw [Real.coe_toNNReal (Real.pi^2*y.1^3) (mul_nonneg (sq_nonneg _) (pow_nonneg hs.le _))]
  simp only [eulerMode,periodQuaternion,mode_smul,he,
    smul_smul,materialMode,one_pow,div_one]

theorem eulerShell_gram {a : ℝ} (ha : 0<a) (i j : Fin 3) :
    (∫ y, ⟪eulerMode a i y,eulerMode a j y⟫_ℝ ∂scaledVolume a) = if i=j then shellMass else 0 := by
  have hv := (eulerShellChart ha).volume
  change (scaledVolume a).restrict univ = Measure.map id _ at hv
  rw [Measure.restrict_univ,Measure.map_id] at hv
  calc
    _ = ⟪unitShellField angularLaw i,unitShellField angularLaw j⟫_ℝ := by
      rw [hv,integral_withDensity_eq_integral_smul (eulerShellChart ha).measurable_density,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [eulerMode_material ha i,eulerMode_material ha j] with y hi hj
      change ((eulerShellChart ha).density y : ℝ)*_ = _
      rw [← hi,← hj,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
        Real.sq_sqrt ((eulerShellChart ha).density y).coe_nonneg]
    _ = _ := by
      have h := congrArg (fun (A : PeriodMatrix) => A i j) (unitShellField_matrix angularLaw)
      change ⟪unitShellField angularLaw i,unitShellField angularLaw j⟫_ℝ =
        (shellMass • (1 : PeriodMatrix)) i j at h
      rw [h]
      by_cases e : i=j <;> simp [e]
end Ricci5.EguchiHanson.PeriodForm
