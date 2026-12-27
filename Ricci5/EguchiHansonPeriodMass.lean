import Ricci5.EguchiHansonPeriodForm
import Ricci5.QuaternionCapModes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Explicit cutoff mass for the normalized regular Eguchi–Hanson period form.
Both Euler angles φ and ψ run over 2π, as on the quotient link. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace Quaternion Matrix.Norms.Operator
namespace Ricci5.EguchiHanson.PeriodForm
open Ricci5.PeriodMoments Ricci5.PeriodMoments.QuaternionFrame

/-- Coefficient of the period form in the oriented quaternion frame with one axis reversed. -/
def periodQuaternion (a r : ℝ) : ℍ := (a/r)^4 • frame 3

theorem periodQuaternion_norm_sq (a r : ℝ) : ‖periodQuaternion a r‖^2 = (a/r)^8 := by
  simp only [periodQuaternion, norm_smul, mul_pow, frame_norm_sq, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (a/r)^4 by positivity)]
  ring

/-- Use the oriented coframe (e⁰,−e¹,e²,e³) to compare the exterior derivative
to the quaternion appearing in the integrated matrix. -/
def orientedCoframe (a : ℝ) (x : Space4) (k i : Fin 4) :=
  if k=1 then -orthCoframe a x k i else orthCoframe a x k i

theorem exteriorDerivative_quaternion {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ chart a)
    (i j : Fin 4) :
    exteriorDerivative a x i j =
      ∑ k, ∑ l, ⟪frame k * periodQuaternion a (x 0), frame l⟫_ℝ *
        orientedCoframe a x k i * orientedCoframe a x l j := by
  rw [exteriorDerivative_in_frame ha hx]
  simp only [periodQuaternion, Algebra.mul_smul_comm, real_inner_smul_left, right_k_entry]
  simp (config := {decide := true}) [Fin.sum_univ_four, orientedCoframe, wedge]
  ring

/-- Angular integral of the density of the very same metric used in the curvature calculation. -/
def linkVolume (a r : ℝ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2*Real.pi), ∫ ψ in (0:ℝ)..(2*Real.pi),
    Real.sqrt (metric a ![r,θ,φ,ψ]).det

theorem linkVolume_eq {a r : ℝ} (ha : 0 < a) (hr : a < r) :
    linkVolume a r = Real.pi^2 * r^3 := by
  have hd (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) (φ ψ : ℝ) :
      Real.sqrt (metric a ![r,θ,φ,ψ]).det = r^3 * Real.sin θ / 8 :=
    volume_density ha _ hr hθ
  unfold linkVolume
  calc
    _ = ∫ θ in (0:ℝ)..Real.pi, ((2*Real.pi)^2*r^3/8)*Real.sin θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      simp_rw [hd θ hθ]
      rw [intervalIntegral.integral_const, intervalIntegral.integral_const]
      simp only [smul_eq_mul, sub_zero]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_sin]; simp; ring

/-- Radial density after including the a⁻⁴ moment normalization and angular volume. -/
def radialEnergy (a r : ℝ) : ℝ := (4*Real.pi^2*a^4) * r^(-5:ℤ)

theorem radial_pairing {a r : ℝ} (ha : 0 < a) (hr : a < r) (i j : Fin 3) :
    (a^4)⁻¹ * ⟪mode i (periodQuaternion a r), mode j (periodQuaternion a r)⟫_ℝ *
      linkVolume a r = if i=j then radialEnergy a r else 0 := by
  rw [mode_inner, periodQuaternion_norm_sq, linkVolume_eq ha hr]
  by_cases h : i=j
  · rw [if_pos h, if_pos h]
    unfold radialEnergy
    have hn := (ha.trans hr).ne'
    norm_num [zpow_neg]
    field_simp [ha.ne', hn]
  · simp [h]

def shellMass : ℝ := 65*Real.pi^2/1296

theorem shellMass_pos : 0 < shellMass := by unfold shellMass; positivity

/-- Radial integration over [2a,3a] is exactly independent of the cap radius. -/
theorem shell_integral {a : ℝ} (ha : 0 < a) :
    ∫ r in 2*a..3*a, radialEnergy a r = shellMass := by
  have ho : (0:ℝ) ∉ uIcc (2*a) (3*a) := by
    rw [uIcc_of_le (by linarith)]
    intro h
    linarith [h.1]
  unfold radialEnergy shellMass
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, ho⟩)]
  norm_num [zpow_neg]
  field_simp [ha.ne']
  ring

/-- The actual test/multiplier integral on the full regular model, with their product
as cutoff. The normalized tensor pairing is taken before any radial simplification. -/
def radialModelMatrix (a : ℝ) (cut : ℝ → ℝ) : PeriodMatrix :=
  Matrix.of fun i j => ∫ r in Ioi a, cut r * ((a^4)⁻¹ *
    ⟪mode i (periodQuaternion a r), mode j (periodQuaternion a r)⟫_ℝ * linkVolume a r)

def radialModelMass (a : ℝ) (cut : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi a, cut r * radialEnergy a r

/-- Exact normalized energy beyond any regular radius. At R=a the total mass is π². -/
theorem radialEnergy_tail (a : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ r in Ioi R, radialEnergy a r = Real.pi^2*(a/R)^4 := by
  have hi := integral_Ioi_rpow_of_lt (a := ((-5:ℤ):ℝ)) (by norm_num) hR
  rw [show ((-5:ℤ):ℝ)+1 = ((-4:ℤ):ℝ) by norm_num] at hi
  simp only [Real.rpow_intCast] at hi
  unfold radialEnergy
  rw [integral_const_mul, hi]
  norm_num [zpow_neg]
  field_simp [hR.ne']

theorem radialModelMass_one {a : ℝ} (ha : 0 < a) :
    radialModelMass a (fun _ => 1) = Real.pi^2 := by
  simpa only [radialModelMass, one_mul, div_self ha.ne', one_pow, mul_one] using radialEnergy_tail a ha

theorem radialModelMatrix_eq {a : ℝ} (ha : 0 < a) (cut : ℝ → ℝ) :
    radialModelMatrix a cut = radialModelMass a cut • (1 : PeriodMatrix) := by
  ext i j
  change (∫ r in Ioi a, cut r * ((a^4)⁻¹ * ⟪_,_⟫_ℝ * linkVolume a r)) = _
  have eq : (fun r => cut r * ((a^4)⁻¹ *
      ⟪mode i (periodQuaternion a r),mode j (periodQuaternion a r)⟫_ℝ * linkVolume a r)) =ᵐ[volume.restrict (Ioi a)]
      fun r => cut r * (if i=j then radialEnergy a r else 0) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    rw [radial_pairing ha hr]
  rw [integral_congr_ae eq]
  by_cases h : i=j <;> simp [h, radialModelMass]

theorem radialEnergy_integrable {a : ℝ} (ha : 0 < a) : IntegrableOn (radialEnergy a) (Ioi a) := by
  have hpow : IntegrableOn (fun r : ℝ => r^(-5:ℤ)) (Ioi a) := by
    simpa only [Real.rpow_intCast] using (integrableOn_Ioi_rpow_of_lt (a := ((-5:ℤ):ℝ))
      (by norm_num) ha)
  exact hpow.const_mul _

theorem radialModelMass_lower {a : ℝ} (ha : 0 < a) {cut : ℝ → ℝ}
    (hcut : Measurable cut) (hb : ∀ r ∈ Ioi a, cut r ∈ Icc 0 1)
    (hs : ∀ r ∈ Ioc (2*a) (3*a), cut r = 1) : shellMass ≤ radialModelMass a cut := by
  have he := radialEnergy_integrable ha
  have hb' : ∀ᵐ r ∂volume.restrict (Ioi a), ‖cut r‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    simpa [Real.norm_eq_abs, abs_of_nonneg (hb r hr).1] using (hb r hr).2
  have hint : IntegrableOn (fun r => cut r * radialEnergy a r) (Ioi a) :=
    Integrable.bdd_mul he hcut.aestronglyMeasurable hb'
  have hn : 0 ≤ᵐ[volume.restrict (Ioi a)] fun r => cut r * radialEnergy a r := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    have hrpos : 0 < r := ha.trans hr
    exact mul_nonneg (hb r hr).1 (by unfold radialEnergy; positivity)
  have sub : Ioc (2*a) (3*a) ⊆ Ioi a := fun r hr => (by linarith [hr.1] : a < r)
  rw [← shell_integral ha, intervalIntegral.integral_of_le (by linarith), radialModelMass]
  calc
    _ = ∫ r in Ioc (2*a) (3*a), cut r * radialEnergy a r := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      change radialEnergy a r = cut r * radialEnergy a r
      rw [hs r hr, one_mul]
    _ ≤ _ := setIntegral_mono_set hint hn (.of_forall sub)

end Ricci5.EguchiHanson.PeriodForm
