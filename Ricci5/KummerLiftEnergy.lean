import Ricci5.KummerEncodeScale
import Ricci5.KummerWeightedComparison
import Ricci5.KummerConeCovectors

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Away from the vertex, the Euclidean lift controls the unit cap dual
energy, uniformly in the affine side and in the distance from the vertex. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine

private theorem lift_flat_energy {p : C2} (hp : 1/4 ≤ radiusSq p) (v : C2) :
    energy (radiusSq p) 1 p v ≤ 5 * energy (EHMaximum.Q 1 p) 1 p v := by
  have hr : 0 < radiusSq p := lt_of_lt_of_le (by norm_num) hp
  have hq := EHMaximum.Q_pos one_pos p
  have sq : (EHMaximum.Q 1 p)^2 = 1 + (radiusSq p)^2 := by
    rw [EHMaximum.Q, one_pow, Real.sq_sqrt (add_nonneg zero_le_one (fibreSquare_nonneg p)),
      radiusSq_square]
    rfl
  have low : radiusSq p ≤ 5 * EHMaximum.Q 1 p := by
    nlinarith only [sq, hr, hq]
  have high : EHMaximum.Q 1 p ≤ 5 * radiusSq p := by
    nlinarith only [sq, hr, hq, hp, sq_nonneg (radiusSq p - 1/4)]
  rw [energy, energy, mul_add, ← mul_assoc, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _))
    (mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _))
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right low (sq_nonneg _)
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [high]

theorem lift_energy {a : C2} {i : Bool} (hl : lead i a ≠ 0) (hn : 1/4 ≤ flatNorm a)
    (w : C2) : HodgeOverlap.affineDualSquare 1 (encodeFlat i a) w ≤
      5 * realSquare (encodeCov i a w) := by
  let u := encodeCov i a w
  have hu : 0 ≤ realSquare u := add_nonneg (Complex.normSq_nonneg _)
    (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  have fl : flatNorm u ≤ realSquare u := by
    unfold flatNorm realSquare
    linarith only [Complex.normSq_nonneg u.2]
  rw [← unit_dual, ← cap_optimal (EHMaximum.Q_pos one_pos _) one_pos
    (mul_nonneg (by norm_num) hu)]
  intro v
  obtain ⟨t, rfl⟩ := encode_surjective i hl v
  have bound := (flat_optimal hu u).mpr fl t
  have pulled := encode_pullbacks i hl
  have compare := lift_flat_energy (pulled.1.symm ▸ hn) (fderiv ℂ (encodeFlat i) a t)
  rw [pulled.1, pulled.2.2 t] at compare
  rw [show covPair w (fderiv ℂ (encodeFlat i) a t) = covPair u t by
    rw [show u = encodeCov i a w from rfl, encodeCov, coefficients_eval,
      ContinuousLinearMap.comp_apply, covMap_apply]]
  exact bound.trans ((mul_le_mul_of_nonneg_left compare hu).trans_eq (by unfold u; ring))

end Ricci5.Kummer.RealGeometry
