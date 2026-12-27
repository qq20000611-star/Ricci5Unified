import Ricci5.KummerWeightScaling
import Ricci5.KummerPatchUnweight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The holomorphic encoding intertwines ordinary dilation with the
line-bundle dilation. Differentiating gives the corresponding identity
for normalized one-forms. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine
open Concentration.Physical.CutMetric

def encodeCov (i : Bool) (p w : C2) :=
  FibreWeight.coefficients ((covMap w).comp (fderiv ℂ (encodeFlat i) p))

theorem encode_scaled {a : ℝ} (ha : 0 < a) (i : Bool) (p : C2) :
    encodeFlat i (a • p) = CapHodgeScale.linear a (encodeFlat i p) := by
  have lead_eq : lead i (a • p) = a • lead i p := by cases i <;> rfl
  have other_eq : other i (a • p) = a • other i p := by cases i <;> rfl
  rw [CapHodgeScale.linear_apply, CapScale.dilate, encodeFlat, lead_eq, other_eq]
  apply Prod.ext
  · exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ha.ne')
  · change (a • lead i p)^2 = (a^2 : ℝ) • (lead i p)^2
    rw [Complex.real_smul, Complex.real_smul, mul_pow, Complex.ofReal_pow]

private theorem encode_deriv_scaled {a : ℝ} (ha : 0 < a) (i : Bool) {p : C2}
    (hl : lead i p ≠ 0) (v : C2) :
    a • fderiv ℂ (encodeFlat i) (a • p) v =
      CapHodgeScale.linear a (fderiv ℂ (encodeFlat i) p v) := by
  let A := a • ContinuousLinearMap.id ℝ C2
  have nz : lead i (A p) ≠ 0 := by
    rw [show lead i (A p) = a • lead i p by cases i <;> rfl]
    exact smul_ne_zero ha.ne' hl
  have h := ((encode_analytic i hl).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have k := ((encode_analytic i nz).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have left := k.comp p A.hasFDerivAt
  have right := (CapHodgeScale.linear a).hasFDerivAt.comp p h
  have eq : encodeFlat i ∘ A = CapHodgeScale.linear a ∘ encodeFlat i :=
    funext (encode_scaled ha i)
  rw [eq] at left
  have ev := congrArg (fun L : C2 →L[ℝ] C2 => L v) (left.unique right)
  change ((fderiv ℂ (encodeFlat i) (a • p)).restrictScalars ℝ) (a • v) = _ at ev
  rw [map_smul] at ev
  exact ev

theorem encode_cov_scaled {a : ℝ} (ha : 0 < a) (ν : ℝ) (u : OneForm) (b : Tip)
    (i : Bool) {p : C2} (hl : lead i p ≠ 0) :
    a^ν • inLift u b i (a • p) = encodeCov i p (capNormal a (-ν) u b i (encodeFlat i p)) := by
  have pair_scale (r : ℝ) (v w : C2) : covPair (r • v) w = r • covPair v w := by
    simp [covPair, Complex.real_smul]
    ring
  have pair_linear (v w : C2) :
      covPair (CapHodgeScale.linear a v) w = covPair v (CapHodgeScale.linear a w) := by
    simp [covPair, CapHodgeScale.linear_apply, CapScale.dilate, Complex.real_smul]
    ring
  have pair_right (v w : C2) : covPair v (a • w) = a • covPair v w := by
    simp [covPair, Complex.real_smul]
    ring
  have ev (v : C2) : covPair (a^ν • inLift u b i (a • p)) v =
      covPair (encodeCov i p (capNormal a (-ν) u b i (encodeFlat i p))) v := by
    rw [pair_scale, inLift, encodeCov, coefficients_eval, coefficients_eval,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, covMap_apply,
      covMap_apply, encode_scaled ha, capNormal, CapHodgeScale.pull, pair_scale,
      pair_linear, ← encode_deriv_scaled ha i hl, pair_right,
      SchauderPatch.multiplier_rpow ha, mul_smul, inv_smul_smul₀ ha.ne']
  exact Prod.ext (by simpa [covPair] using ev (1,0)) (by simpa [covPair] using ev (0,1))

end Ricci5.Kummer.RealGeometry
