import Ricci5.EguchiHansonMetricShells
import Ricci5.LocalizedCapGram

/-! The rotating period modes as actual elements of the fibre Hilbert
space, with physical radial cutoff and a^{-2} normalization. -/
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

theorem rotation_cont (q : ℍ) (i : Fin 3) : Continuous (fun x => rotatedMode x q i) := by
  fin_cases i <;> simp [rotatedMode] <;> fun_prop

theorem radius_cont (ha : 0<a) : Continuous (distanceR a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have v : 1-x.val.1^2≠0 := (show 0<1-x.val.1^2 from by
    nlinarith [x.property.1.1,x.property.1.2]).ne'
  unfold distanceR radial
  fun_prop (disch:=positivity)

theorem mode_cont (ha : 0<a) (i : Fin 3) : Continuous (modeField a i) := by
  have r : ∀ x, distanceR a x≠0 := fun x => (ha.trans (distanceR_gt ha x)).ne'
  have g : Continuous (fun x => (a/distanceR a x)^4) :=
    (continuous_const.div (radius_cont ha) r).pow 4
  have f : Continuous (fun x : OpenChart => x.val.2.2.2) := by fun_prop
  have eq : modeField a i=fun x =>
      (a/distanceR a x)^4 • rotatedMode x.val.2.2.2 (frame 3) i := by
    funext x
    rw [modeField,periodQuaternion,rotated_smul]
    rfl
  rw [eq]
  exact g.smul ((rotation_cont _ _).comp f)

theorem mode_size (a : ℝ) (i : Fin 3) (x : OpenChart) :
    ‖modeField a i x‖=2*a^4/(distanceR a x)^4 := by
  have t : ‖modeField a i x‖^2=(2*a^4/(distanceR a x)^4)^2 := by
    rw [←real_inner_self_eq_norm_sq,modeField,rotatedMode_inner,mode_inner,if_pos rfl,
      periodQuaternion_norm_sq,distanceR,div_pow,div_pow]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp t

theorem mode_mem (ha : 0<a) (i : Fin 3) : MemLp (modeField a i) 2 (chartVol ha) := by
  have p := envelope_integrable (σ:=2) (C:=2*a^4) ha (by norm_num) (by positivity)
  refine p.of_le (mode_cont ha i).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have r := ha.trans (distanceR_gt ha x)
  rw [mode_size]
  change _≤‖2*a^4*(distanceR a x)^(-((2:ℝ)+2))‖
  rw [Real.norm_eq_abs,Real.rpow_neg r.le,show ((2:ℝ)+2)=(↑(4:ℕ) : ℝ) by norm_num,
    Real.rpow_natCast,div_eq_mul_inv]
  exact le_abs_self _

def testMode (a : ℝ) (cut : RadialCutoff a) (i : Fin 3) (x : OpenChart) :=
  (a^2)⁻¹ • (cut.val (distanceR a x) • modeField a i x)

theorem mode_cut_mem (ha : 0<a) (cut : RadialCutoff a) (i : Fin 3) :
    MemLp (testMode a cut i) 2 (chartVol ha) := by
  have me := (cut.measurable.comp (distanceR_meas a)).aestronglyMeasurable (μ:=chartVol ha)
  refine MemLp.const_smul (𝕜:=ℝ) (f:=fun x => cut.val (distanceR a x) • modeField a i x) ?_ _
  apply (mode_mem ha i).of_le (me.smul (mode_mem ha i).aestronglyMeasurable)
  apply ae_of_all
  intro x
  have h := cut.range (distanceR a x) (distanceR_gt ha x)
  change ‖cut.val (distanceR a x) • modeField a i x‖ ≤ ‖modeField a i x‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1]
  exact mul_le_of_le_one_left (norm_nonneg _) h.2

def testLp (ha : 0<a) (cut : RadialCutoff a) (i : Fin 3) : Fibre ha :=
  (mode_cut_mem ha cut i).toLp _

theorem testLp_eq (ha : 0<a) (cut : RadialCutoff a) (i : Fin 3) :
    (testLp ha cut i : OpenChart → Columns)=ᵐ[chartVol ha]testMode a cut i :=
  (mode_cut_mem ha cut i).coeFn_toLp

end Ricci5.EguchiHanson.Link
