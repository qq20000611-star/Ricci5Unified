import Ricci5.KummerCovectorEnergy
import Ricci5.KummerAnnularLift

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The dual length of a genuine one-form in the punctured flat lift.
The derivative of the covering coordinates is an actual isomorphism. -/
noncomputable section
open Function Set
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric HodgeAffine Annular

private def combination (p c : C2) := c.1 • transverse p+c.2 • p

private theorem combination_surj {p : C2} (hb : 0<flatNorm p) : Surjective (combination p) := by
  intro v
  let b : ℂ := (flatNorm p:ℂ)
  have hn : b≠0 := Complex.ofReal_ne_zero.mpr hb.ne'
  refine ⟨(b⁻¹*area p v,b⁻¹*radialLinear p v),?_⟩
  change (b⁻¹*area p v) • transverse p+(b⁻¹*radialLinear p v) • p=v
  rw [←smul_smul,←smul_smul,←smul_add,split_tangent,smul_smul]
  simp [b,hn]

private theorem combinations (p c : C2) :
    area p (combination p c)=c.1*(flatNorm p:ℂ) ∧ radialLinear p (combination p c)=c.2*(flatNorm p:ℂ) := by
  have eA : area p (combination p c)=c.1*area p (transverse p)+c.2*area p p := by
    simp [combination,area]; ring
  have eB : radialLinear p (combination p c)=c.1*radialLinear p (transverse p)+c.2*radialLinear p p := by
    simp [combination,radialLinear]; ring
  obtain ⟨e₁,e₂,e₃,e₄⟩ := perp_values p
  simp [eA,eB,e₁,e₂,e₃,e₄]

def coneDual (Q D : ℝ) (p w : C2) := diagonal Q⁻¹ (D/Q*(flatNorm p)^2)⁻¹
  (covPair w (transverse p),covPair w p)

theorem cone_optimal {Q D M : ℝ} {p : C2} (hQ : 0<Q) (hD : 0<D) (hb : 0<flatNorm p) (hM : 0≤M) (w : C2) :
    (∀ v, Complex.normSq (covPair w v)≤M*flatEnergy Q D p v) ↔ coneDual Q D p w≤M := by
  let W : C2 := (covPair w (transverse p),covPair w p)
  have pair (c : C2) : covPair w (combination p c)=covPair W c := by
    simp [combination,W,covPair]; ring
  have en (c : C2) : flatEnergy Q D p (combination p c)=diagonal Q (D/Q*(flatNorm p)^2) c := by
    obtain ⟨eA,eB⟩ := combinations p c
    simp only [flatEnergy,eA,eB,Complex.normSq_mul,Complex.normSq_ofReal,diagonal]
    field_simp [hb.ne',hQ.ne']
  rw [coneDual,←diagonal_optimal hQ (mul_pos (div_pos hD hQ) (sq_pos_of_pos hb)) hM]
  constructor
  · intro h c; simpa only [pair,en] using h (combination p c)
  · intro h v
    obtain ⟨c,rfl⟩ := combination_surj hb v
    rw [pair,en]; exact h c

/-- Pointwise genuine coefficients in a Kummer chart; the outside value is
only a total extension and is never used in an estimate. -/
def representative (u : OneForm) (i : ChartIndex) (z : C2) : C2 := by
  classical
  exact if h : z∈i.domain then chartCoeffs (i.atParam ⟨z,h⟩) (u _) else 0

theorem representative_at (u : OneForm) (i : ChartIndex) (p : i.domain) :
    representative u i p.val=chartCoeffs (i.atParam p) (u _) := by simp [representative,p.property]

def covMap (w : C2) : C2 →L[ℂ] ℂ :=
  w.1 • ContinuousLinearMap.fst ℂ ℂ ℂ+w.2 • ContinuousLinearMap.snd ℂ ℂ ℂ

theorem covMap_apply (w v : C2) : covMap w v=covPair w v := rfl

def inLift (u : OneForm) (b : Tip) (s : Bool) (p : C2) := coefficients
  ((covMap (representative u (.cap b s) (encodeFlat s p))).comp (fderiv ℂ (encodeFlat s) p))

theorem lift_eval (u : OneForm) (b : Tip) (s : Bool) {f : affineDomain} {p : C2} (hp : encodeFlat s p=f.val)
    (v : C2) : covPair (inLift u b s p) v=u (chartParam b s f)
      (((ChartIndex.cap b s).atParam f).components.symm (fderiv ℂ (encodeFlat s) p v)) := by
  rw [inLift,coefficients_eval,ContinuousLinearMap.comp_apply,covMap_apply,hp,representative_at u (.cap b s) f,chart_eval]
  rfl

theorem encode_surjective (s : Bool) {p : C2} (hp : lead s p≠0) : Surjective (fderiv ℂ (encodeFlat s) p) := by
  apply (LinearMap.injective_iff_surjective (f:=(fderiv ℂ (encodeFlat s) p).toLinearMap)).mp
  intro v w e
  by_contra h
  have hz : fderiv ℂ (encodeFlat s) p (v-w)=0 := by rw [map_sub]; exact sub_eq_zero.mpr e
  have he := (encode_pullbacks s hp).2.2 (v-w)
  rw [hz] at he
  have hv := flatNorm_positive (sub_ne_zero.mpr h)
  simp [energy,vertical] at he
  linarith

theorem dual_in_lift (P : BackgroundScale) (u : OneForm) (b : Tip) (s : Bool) {f : affineDomain} {p : C2}
    (hp : encodeFlat s p=f.val) (hl : lead s p≠0) (hb : 0<flatNorm p) :
    dualSquare P (chartParam b s f) (u _)=coneDual (Radial.momentum P.a P.S (flatNorm p))
      (Radial.density P.a P.S (flatNorm p)) p (inLift u b s p) := by
  let Q:=Radial.momentum P.a P.S (flatNorm p)
  let D:=Radial.density P.a P.S (flatNorm p)
  have hQ : 0<Q := Radial.momentum_pos _ _ hb
  have hD : 0<D := Radial.density_positive P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small hb
  let F:=(ChartIndex.cap b s).atParam f
  let T (v:C2):=F.components.symm (fderiv ℂ (encodeFlat s) p v)
  have surj : Surjective T := F.components.symm.surjective.comp (encode_surjective s hl)
  have en (v : C2) : P.energy (chartParam b s f) (T v)=flatEnergy Q D p v := by
    have e := P.energy_in_frame F (mem_univ _) (T v)
    change P.energy _ (T v)=_ at e
    rw [show F.components (T v)=_ from F.components.apply_symm_apply _] at e
    apply e.trans
    change backgroundEnergy P.a P.S f.val _=_
    rw [←hp]; exact Forms.encode_energy P s hl v
  have equiv (M : ℝ) (hm : 0≤M) : dualSquare P (chartParam b s f) (u _)≤M ↔ coneDual Q D p (inLift u b s p)≤M := by
    rw [dual_test _ _ _ hm,←cone_optimal hQ hD hb hm]
    constructor
    · intro H v; rw [lift_eval u b s hp,←en]; exact H _
    · intro H v
      obtain ⟨v,rfl⟩ := surj v
      rw [en,←lift_eval u b s hp]; exact H v
  have nonneg : 0≤coneDual Q D p (inLift u b s p) := add_nonneg
    (mul_nonneg (inv_nonneg.mpr hQ.le) (Complex.normSq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr (mul_nonneg (div_nonneg hD.le hQ.le) (sq_nonneg _))) (Complex.normSq_nonneg _))
  exact le_antisymm ((equiv _ nonneg).mpr le_rfl) ((equiv _ (dual_nonneg _ _ _)).mp le_rfl)

end Ricci5.Kummer.FibreWeight
