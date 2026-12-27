import Ricci5.KummerCriticalFirst

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Uniform critical squared energy of the self-dual part of the first correction. -/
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


theorem uniform_first_critical (C : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R ∈ Ioc (0:ℝ) 1, ∀ (p u : Labels) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → M.densityClose →
      ∀ (A : Mat), A * intersection (relativePeriod (R^8) p u) * Aᵀ = 1 →
      ∀ (g : GaugeMetric) (β : SmoothPotentialTriple), M.SolvesBalanceStep g A originTriple β →
      (∫ y, criticalWeight (R^8) y * M.positiveTotal β y ∂flatMeasure) ≤ B*(errorSize (R^8))^2 := by
  obtain ⟨J,jp,mass⟩ := critical_mass
  obtain ⟨H,hp,err⟩ := critical_determinant_error C
  let D := (Fintype.card Tip : ℝ)*C ^ 2
  have dp : 0 ≤ D := by unfold D; positivity
  refine ⟨18*H*D+9*D^2*J,by positivity,?_⟩
  intro R hr p u s M h hm det A hn g β step
  have rp := hr.1
  have m : (∑ b, magnitude (relativePeriod (R^8) p u b)^2) ≤ D*R^32 := relative_period_mass rp hm
  have b := M.first_weighted_integral h det hn step (pow_pos rp 8)
    (mass _ ⟨pow_pos rp _,pow_le_one₀ rp.le hr.2⟩) (err R rp p u s M h hm)
  have e : (errorSize (R^8))^2 = R^(53/2:ℝ)*R^32 := by
    rw [errorSize,←Real.rpow_natCast_mul rp.le,←Real.rpow_mul_natCast rp.le,
      ←Real.rpow_add_natCast rp.ne']
    norm_num
  have e' : (R^32)^2 ≤ (errorSize (R^8))^2 := by
    rw [e,sq]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge rp hr.2 (by norm_num)
  apply b.trans
  rw [add_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left m (by positivity : (0:ℝ) ≤ 18*(H*R^(53/2:ℝ)))).trans
    rw [e]
    exact le_of_eq (by ring)
  · have b₂ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) m 2
    rw [mul_pow] at b₂
    have bound := b₂.trans (mul_le_mul_of_nonneg_left e' (sq_nonneg D))
    linarith only [mul_le_mul_of_nonneg_right bound jp.le]

end Ricci5.Kummer.Forms.IndependentMarking
