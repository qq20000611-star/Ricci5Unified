import Ricci5.KummerWideCapCoercive
import Ricci5.KummerLiftEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The normalized lifted derivative is bounded on the doubled model
ball wherever the lift stays away from the cone vertex. No lower bound
on the leading component, other than nonvanishing, is required. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Schauder Concentration

theorem encode_cov_surjective {i : Bool} {a : C2} (hl : lead i a ≠ 0) :
    Function.Surjective (encodeCov i a) := by
  let D := fderiv ℂ (encodeFlat i) a
  have sur : Function.Surjective D := encode_surjective i hl
  have inj : Function.Injective D :=
    (LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mpr sur
  let G := (LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  intro w
  let u := coefficients ((covMap w).comp G.symm.toContinuousLinearMap)
  have ev (v : C2) : covPair (encodeCov i a u) v = covPair w v := by
    rw [encodeCov, coefficients_eval, ContinuousLinearMap.comp_apply, covMap_apply]
    change covPair (coefficients _) (G v) = _
    rw [coefficients_eval, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, covMap_apply]
  exact ⟨u, Prod.ext (by simpa [covPair] using ev (1,0)) (by simpa [covPair] using ev (0,1))⟩

private theorem bound_lift_pair {K : ℝ} (hk : 0 < K) {u : C2} (hu : realSquare u ≤ K)
    (v : C2) : ‖covPair u v‖ ≤ 2 * Real.sqrt K * ‖v‖ := by
  rw [realSquare,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hu
  have b₁ : ‖u.1‖ ≤ Real.sqrt K := (Real.le_sqrt (norm_nonneg _) hk.le).mpr
    (by linarith only [hu,sq_nonneg ‖u.2‖])
  have b₂ : ‖u.2‖ ≤ Real.sqrt K := (Real.le_sqrt (norm_nonneg _) hk.le).mpr
    (by linarith only [hu,sq_nonneg ‖u.1‖,sq_nonneg ‖u.2‖])
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, two_mul, add_mul]
  exact add_le_add
    (mul_le_mul b₁ (by rw [Prod.norm_def]; exact le_max_left _ _) (norm_nonneg _) (Real.sqrt_nonneg _))
    (mul_le_mul b₂ (by rw [Prod.norm_def]; exact le_max_right _ _) (norm_nonneg _) (Real.sqrt_nonneg _))

theorem lift_frame_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ {p : C2} {h : ℝ} {x : E} {i : Bool} {a : C2} {L : C2 →L[ℂ] C2},
      h ≤ capTestRadius p → x ∈ closedBall (0:E) (2*h) → lead i a ≠ 0 → 1/4 ≤ flatNorm a →
      CenteredCap.location p x = encodeFlat i a →
      (fderiv ℂ (encodeFlat i) a).comp L = (CenteredCap.adapted p).tangent → ‖L‖ ≤ M := by
  obtain ⟨C,hc,coercive⟩ := wide_cap_coercive
  let K := C * (5*4)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨2 * Real.sqrt K, by positivity, ?_⟩
  intro p h x i a L small hx hl hn site df
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have row (u : C2) (hu : realSquare u ≤ 4) : ‖covPair u (L v)‖ ≤ 2*Real.sqrt K*‖v‖ := by
    obtain ⟨w,hw⟩ := encode_cov_surjective hl u
    have weight := coercive small x hx w
    rw [site] at weight
    have bound : realSquare ((CenteredCap.adapted p).dual w) ≤ K := by
      refine weight.trans (mul_le_mul_of_nonneg_left ((lift_energy hl hn w).trans ?_) hc.le)
      rw [hw]
      exact mul_le_mul_of_nonneg_left hu (by norm_num)
    have pair : covPair ((CenteredCap.adapted p).dual w) v = covPair u (L v) := by
      rw [Frame.pair,←df,←hw,encodeCov,coefficients_eval,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply,covMap_apply]
    rw [←pair]
    exact bound_lift_pair hk bound v
  rw [Prod.norm_def]
  exact max_le (by simpa [covPair] using row (1,0) (by norm_num [realSquare]))
    (by simpa [covPair] using row (0,1) (by norm_num [realSquare]))

end Ricci5.Kummer.RealGeometry
