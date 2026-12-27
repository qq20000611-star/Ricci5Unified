import Ricci5.EulerShellMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact L² and moment tails for the four-dimensional Eguchi--Hanson
heat model. In its regular polar chart the radial volume is π² r³ dr.
These bounds include the whole open radial interval from the bolt out. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace Ricci5.EguchiHanson.PeriodForm

abbrev tailBase (R : ℝ) := (volume.restrict (Ioi R)).prod angularLaw

def radialJacobian (y : EulerShell) := ENNReal.ofReal (Real.pi^2*y.1^3)

def endMeasure (R : ℝ) := (tailBase R).withDensity radialJacobian

theorem eulerVolume_at {a : ℝ} (ha : 0<a) (y : EulerShell) (hr : a<y.1)
    (hθ : y.2.1∈Icc 0 Real.pi) :
    Real.sqrt (metric a ![y.1,y.2.1,y.2.2.1,y.2.2.2]).det =
      (Real.sin y.2.1/2)*((2*Real.pi)⁻¹*(2*Real.pi)⁻¹)*(Real.pi^2*y.1^3) := by
  rw [volume_density ha _ hr hθ]
  change y.1^3*Real.sin y.2.1/8=_
  field_simp [Real.pi_ne_zero]; ring

private theorem radial_measurable : Measurable radialJacobian := by unfold radialJacobian; fun_prop

private theorem radius_ae (R : ℝ) : ∀ᵐ y ∂tailBase R, R<y.1 :=
  (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioi R)) (ν:=angularLaw)).ae
    (ae_restrict_mem (μ:=volume) measurableSet_Ioi)

private theorem radial_rewrite {R d : ℝ} (hR : 0<R) :
    (fun y : EulerShell => (radialJacobian y).toReal • y.1^(-d)) =ᵐ[tailBase R]
      (fun y => Real.pi^2*y.1^(3-d)) := by
  filter_upwards [radius_ae R] with y hy
  have pos := hR.trans hy
  simp only [radialJacobian,ENNReal.toReal_ofReal (show 0≤Real.pi^2*y.1^3 by positivity),smul_eq_mul]
  rw [mul_assoc,←Real.rpow_natCast y.1 3,←Real.rpow_add pos]
  congr 2

theorem radial_power_integrable {R d : ℝ} (hR : 0<R) (hd : 4<d) :
    Integrable (fun y : EulerShell => y.1^(-d)) (endMeasure R) := by
  apply (integrable_withDensity_iff_integrable_smul' radial_measurable
    (ae_of_all (tailBase R) (fun y => ENNReal.ofReal_lt_top))).2
  have hi := (integrableOn_Ioi_rpow_of_lt (a:=3-d) (by linarith) hR).const_mul (Real.pi^2)
  exact (hi.comp_fst angularLaw).congr (radial_rewrite hR).symm

theorem radial_power_integral {R d : ℝ} (hR : 0<R) (hd : 4<d) :
    (∫ y : EulerShell, y.1^(-d) ∂endMeasure R)=Real.pi^2*R^(4-d)/(d-4) := by
  rw [endMeasure,integral_withDensity_eq_integral_toReal_smul radial_measurable
    (ae_of_all _ (fun y => ENNReal.ofReal_lt_top)),integral_congr_ae (radial_rewrite hR)]
  change (∫ y : EulerShell, (fun r : ℝ => Real.pi^2*r^(3-d)) y.1 ∂tailBase R)=_
  rw [integral_fun_fst (μ:=volume.restrict (Ioi R)) (ν:=angularLaw) (fun r : ℝ => Real.pi^2*r^(3-d)),probReal_univ,one_smul,integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hR,show 3-d+1=4-d by ring]
  have hn : 4-d≠0 := by linarith
  have hp : d-4≠0 := by linarith
  field_simp [hn,hp]; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Absolute integrability and a quantitative tail bound for scalar sources. -/
theorem scalar_tail {R d C : ℝ} (hR : 0<R) (hd : 4<d) {f : EulerShell → ℝ}
    (hf : AEStronglyMeasurable f (endMeasure R))
    (bound : ∀ᵐ y ∂endMeasure R, |f y|≤C*y.1^(-d)) :
    Integrable f (endMeasure R) ∧ (∫ y, |f y| ∂endMeasure R)≤C*(Real.pi^2*R^(4-d)/(d-4)) := by
  have major := (radial_power_integrable hR hd).const_mul C
  have hi := major.mono' hf bound
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ y : EulerShell, C*y.1^(-d) ∂endMeasure R := integral_mono_ae hi.abs major bound
    _ = _ := by rw [integral_const_mul,radial_power_integral hR hd]

theorem end_radius {R : ℝ} : ∀ᵐ y ∂endMeasure R, R<y.1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (radius_ae R)

set_option maxHeartbeats 800000 in
/-- Both differentiated heat fields have decay r^(-σ-2); this estimate
gives an explicit L² bound independent of axial position and past time. -/
theorem heat_derivative_L2 {R σ C : ℝ} (hR : 0<R) (hs : 0<σ) {W : EulerShell → H}
    (hm : AEStronglyMeasurable W (endMeasure R))
    (bound : ∀ᵐ y ∂endMeasure R, ‖W y‖≤C*y.1^(-(σ+2))) :
    MemLp W 2 (endMeasure R) ∧
      (∫ y, ‖W y‖^2 ∂endMeasure R)≤C^2*(Real.pi^2*R^(-2*σ)/(2*σ)) := by
  have hb : ∀ᵐ y ∂endMeasure R, |‖W y‖^2| ≤ C^2*y.1^(-(2*σ+4)) := by
    filter_upwards [bound,end_radius (R:=R)] with y hy hr
    have e := pow_le_pow_left₀ (norm_nonneg (W y)) hy 2
    rw [mul_pow,←Real.rpow_mul_natCast (hR.trans hr).le] at e
    norm_num only [Nat.cast_ofNat] at e
    rw [show -(σ+2)*(2:ℝ)=-(2*σ+4) by ring] at e
    rw [abs_of_nonneg (sq_nonneg ‖W y‖)]
    exact e
  have meas : AEStronglyMeasurable (fun y => ‖W y‖^2) (endMeasure R) := hm.norm.pow 2
  obtain ⟨hi,est⟩ := scalar_tail (C:=C^2) (f:=fun y => ‖W y‖^2) hR (d:=2*σ+4) (by linarith) meas hb
  refine ⟨(memLp_two_iff_integrable_sq_norm (f:=W) hm).2 hi,?_⟩
  have aeq : (fun y : EulerShell => |‖W y‖^2|)=(fun y => ‖W y‖^2) :=
    funext fun y => abs_of_nonneg (sq_nonneg ‖W y‖)
  rw [aeq,show 4-(2*σ+4)= -2*σ by ring,show 2*σ+4-4=2*σ by ring] at est
  exact est

theorem mode_moment_tail {R σ C D : ℝ} (hR : 0<R) (hs : 0<σ) {U Z : EulerShell → H}
    (hm : AEStronglyMeasurable U (endMeasure R)) (hz : AEStronglyMeasurable Z (endMeasure R))
    (bf : ∀ᵐ y ∂endMeasure R, ‖U y‖≤C*y.1^(-σ))
    (bz : ∀ᵐ y ∂endMeasure R, ‖Z y‖≤D*y.1^(-(4:ℝ))) :
    Integrable (fun y => ⟪U y,Z y⟫) (endMeasure R) ∧
      (∫ y, |⟪U y,Z y⟫| ∂endMeasure R) ≤ (C*D)*(Real.pi^2*R^(-σ)/σ) := by
  have hb : ∀ᵐ y ∂endMeasure R, |⟪U y,Z y⟫|≤(C*D)*y.1^(-(σ+4)) := by
    filter_upwards [bf,bz,end_radius (R:=R)] with y hu hv hr
    apply (abs_real_inner_le_norm _ _).trans
    convert mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu) using 1
    rw [show -(σ+4)= -σ + (-(4:ℝ)) by ring,Real.rpow_add (hR.trans hr)]
    ring
  have est := scalar_tail hR (d:=σ+4) (by linarith) (hm.inner hz) hb
  simpa only [show 4-(σ+4)= -σ by ring,show σ+4-4=σ by ring] using est

end Ricci5.EguchiHanson.PeriodForm
