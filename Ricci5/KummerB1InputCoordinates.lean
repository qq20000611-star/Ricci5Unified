import Ricci5.KummerB1Substitution
import Ricci5.KummerOrbitNaturalCoordinates

/-! The relative parameter ball for the input periods, before any correction of the model. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
open PeriodChart
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace Length

/-- The actual period integral is a coordinate system on this entire ball.
Its image contains the half-sized ball in relative coordinates. -/
structure InputChart (a : ℝ) (ξ : Labels) (r : ℝ) (D : ℕ → ℝ) (F : Labels → Labels) : Prop where
  chart : ∃ e : OpenPartialHomeomorph Labels Labels, (⇑e = F) ∧
    e.source = ball (0:Labels) r ∧
    (∀ v ∈ ball (0:Labels) (r/2), ξ + a^2 • v ∈ e.target) ∧
    ∀ z ∈ e.target, ContDiffAt ℝ (⊤ : WithTop ℕ∞) e.symm z
  smooth : ∀ v ∈ ball (0:Labels) r, ContDiffAt ℝ (⊤ : WithTop ℕ∞) F v
  jets : ∀ v ∈ ball (0:Labels) r, ∀ n,
    ‖iteratedFDeriv ℝ n (fun w => F w - (ξ + a^2 • w)) v‖ ≤ D n * a^6
  rate : ∀ v ∈ ball (0:Labels) r, ∀ n,
    ‖iteratedFDeriv ℝ n (fun w => F w - (ξ + a^2 • w)) v‖ ≤ D n * a^(181/32:ℝ)

def periodScale {l : ℝ} (hl : 0 < l) : Labels ≃ₜ Labels where
  toFun := fun x => l^2 • x
  invFun := fun x => (l^2)⁻¹ • x
  left_inv := inv_smul_smul₀ (pow_pos hl 2).ne'
  right_inv := smul_inv_smul₀ (pow_pos hl 2).ne'
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {a l R r : ℝ} {K : ℕ → ℝ} {ξ : Labels}

theorem chart_scale (hl : 0 < l) (ha : 0 < a) (ha' : a ≤ 1)
    (e : l*R^8 = a) (hk : ∀ n, 0 < K n) {F : Labels → Labels}
    (g : PeriodCoordinates (R^8) (centralLabel a ξ) r K F) :
    InputChart a ξ r (fun n => K n / l^4) (fun v => l^2 • F v) := by
  have rate (v) (hv : v ∈ ball (0:Labels) r) (n : ℕ) :
      ‖iteratedFDeriv ℝ n (fun w => l^2 • F w - (ξ + a^2 • w)) v‖ ≤ (K n / l^4) * a^6 := by
    have eq : (fun w => l^2 • F w - (ξ + a^2 • w)) =
        l^2 • (F - relativePeriod (R^8) (centralLabel a ξ)) := by
      funext w
      rw [Pi.smul_apply,Pi.sub_apply,smul_sub,period_formula ha e]
    rw [eq,jet_scale,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (g.jets v hv n) (sq_nonneg l)).trans_eq
    rw [←e]
    field_simp
  refine ⟨?_,fun v hv => (g.analytic v hv).const_smul (l^2),rate,?_⟩
  · obtain ⟨b,fb,ib,sb,inner,reg⟩ := g.chart
    refine ⟨b.transHomeomorph (periodScale hl),?_,sb,?_,?_⟩
    · funext v
      change l^2 • b v = _
      rw [fb]
    · intro v hv
      change (l^2)⁻¹ • (ξ + a^2 • v) ∈ b.target
      rw [←period_formula ha e,inv_smul_smul₀ (pow_pos hl _).ne']
      exact inner v hv
    · intro z hz
      change ContDiffAt ℝ (⊤ : WithTop ℕ∞) (⇑b.symm ∘ (fun z => (l^2)⁻¹ • z)) z
      rw [ib]
      exact (reg _ hz).comp z (contDiffAt_id.const_smul ((l^2)⁻¹))
  intro v hv n
  apply (rate v hv n).trans
  apply mul_le_mul_of_nonneg_left _ (div_pos (hk n) (pow_pos hl _)).le
  rw [←Real.rpow_natCast a 6]
  exact Real.rpow_le_rpow_of_exponent_ge ha ha' (by norm_num)

end Length
end Ricci5.Kummer.Forms.IndependentMarking
