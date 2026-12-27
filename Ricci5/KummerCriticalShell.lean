import Ricci5.KummerPrescribedPatchControl

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Critical inverse radial weight on the actual transition shells, including small periods. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open RealGeometry.GaugeWeight (radiusAt radius_lower)


open FibreWeight
open RealGeometry.GaugeWeight (radius_pow)


def criticalWeight (a : ℝ) (y : Resolved) := radiusAt a y ^ (-(3/2):ℝ)

theorem criticalWeight_pos {a : ℝ} (ha : 0 < a) (y : Resolved) :
    0 < criticalWeight a y := Real.rpow_pos_of_pos (ha.trans_le (radius_lower ha y)) _

theorem criticalWeight_cont {a : ℝ} (ha : 0 < a) : Continuous (criticalWeight a) := by
  have e : criticalWeight a = fun y => fourth a y ^ (-(3/2)/4:ℝ) :=
    funext fun y => radius_pow ha y _
  rw [e]
  exact (fourth_continuous a).rpow_const fun y => Or.inl (fourth_pos ha y).ne'

theorem criticalWeight_scale {a : ℝ} (ha : 0 < a) (y : Resolved) :
    criticalWeight a y * radiusAt a y ^ 4 = physicalWeight a y ^ 2 := by
  have rp := ha.trans_le (radius_lower ha y)
  rw [criticalWeight,physicalWeight,←Real.rpow_mul_natCast rp.le,←Real.rpow_add_natCast rp.ne']
  norm_num

theorem shell_floor (P : BackgroundScale) {y : Resolved} (h : P.relativeDensity y ≠ 1)
    (a : ℝ) : P.S^2 ≤ fourth a y := by
  obtain ⟨i,p,rfl,hp⟩ := active_charts_cover P.fit y
  cases i with
  | window => exact (h (P.relativeDensity_exterior hp)).elim
  | cap b s =>
    change affineDomain at p
    change P.relativeDensity (chartParam b s p) ≠ 1 at h
    rw [P.relativeDensity_cap,capD] at h
    have le : P.S ≤ radiusSq p := le_of_not_gt fun e => h (Radial.inner_model P.a P.hS e).2
    change P.S^2 ≤ fourth a (chartParam b s p)
    rw [fourth_chart]
    exact (pow_le_pow_left₀ P.hS.le le 2).trans (le_add_of_nonneg_left (by positivity))

theorem critical_shell_error (P : BackgroundScale) (hs : P.S^4 = P.a)
    {R D : ℝ} (hr : 0 < R) (hD : P.S ≤ R^2 * D) (y : Resolved) :
    criticalWeight (R^8) y * |P.relativeDensity y - 1| ≤
      (D^(53/4:ℝ) * cutoffDerivativeBound / 2) * R^(53/2:ℝ) := by
  have sp := P.hS
  have cp := cutoffDerivativeBound_spec.1
  have dp : 0 < D := pos_of_mul_pos_right (sp.trans_le hD) (sq_nonneg _)
  by_cases hz : P.relativeDensity y = 1
  · rw [hz,sub_self,abs_zero,mul_zero]
    positivity
  have w : criticalWeight (R^8) y ≤ P.S^(-(3/4):ℝ) := by
    rw [criticalWeight,radius_pow (pow_pos hr 8)]
    apply (Real.rpow_le_rpow_of_nonpos (pow_pos sp 2) (shell_floor P hz _) (by norm_num :
      (-(3/2):ℝ)/4 ≤ 0)).trans
    rw [←Real.rpow_natCast_mul sp.le]
    norm_num
  have b : |P.relativeDensity y - 1| ≤ P.S^14 * cutoffDerivativeBound / 2 := by
    apply (P.uniform_relativeDensity y).trans
    rw [←hs]
    exact le_of_eq (by field_simp)
  apply (mul_le_mul w b (abs_nonneg _) (by positivity)).trans
  have e : P.S^(-(3/4):ℝ) * P.S^14 = P.S^(53/4:ℝ) := by
    rw [←Real.rpow_add_natCast sp.ne']
    norm_num
  have t := Real.rpow_le_rpow sp.le hD (by norm_num : (0:ℝ) ≤ 53/4)
  rw [Real.mul_rpow (sq_nonneg _) dp.le,←Real.rpow_natCast_mul hr.le,
    show (2:ℕ)*(53/4:ℝ)=53/2 by norm_num] at t
  rw [←mul_div_assoc,←mul_assoc,e]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right t cp) (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_of_eq (by ring)

theorem critical_determinant_error (C : ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ R : ℝ, 0 < R → ∀ (p u : Labels) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → ∀ y,
      criticalWeight (R^8) y * |(M.wedgeDensity y).det - 1| ≤ H*R^(53/2:ℝ) := by
  have nn : 0 ≤ shellCeiling C := Real.sqrt_nonneg _
  have cp := cutoffDerivativeBound_spec.1
  refine ⟨(shellCeiling C)^(53/4:ℝ)*cutoffDerivativeBound/2,by positivity,?_⟩
  intro R hr p u s M h hm y
  obtain ⟨b,e⟩ := M.density_model h y
  rw [e,raw_det _ (realizes_pos h b)]
  exact critical_shell_error _ (h b).2.2.1 hr (shell_bound hr h b (hm b)) y

end Ricci5.Kummer.Forms.IndependentMarking
