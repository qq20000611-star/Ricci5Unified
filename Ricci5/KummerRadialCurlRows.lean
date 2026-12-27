import Ricci5.KummerRadialSources

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The complementary angular field supplies the holomorphic curl. Its
Hermitian divergence vanishes identically in the Kummer metric. -/
noncomputable section
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric HodgeAffine Wirtinger ChartCompactness Annular

private def unrotated (k : ℝ → ℝ) (p : C2) : C2 :=
  ((k (flatNorm p):ℂ)*p.1,(k (flatNorm p):ℂ)*p.2)

def angularField (k : ℝ → ℝ) (p : C2) : C2 :=
  (-(unrotated k p).2,(unrotated k p).1)

private theorem radial_regular {k : ℝ → ℝ} {p : C2} (h : DifferentiableAt ℝ k (flatNorm p)) :
    DifferentiableAt ℝ (fun z => (k (flatNorm z):ℂ)) p :=
  Complex.ofRealCLM.differentiableAt.comp p (h.comp p (flatNorm_smooth.differentiable (by simp) p))

private theorem base_regular {k : ℝ → ℝ} {p : C2} (h : DifferentiableAt ℝ k (flatNorm p)) :
    DifferentiableAt ℝ (unrotated k) p :=
  ((radial_regular h).mul differentiableAt_fst).prodMk ((radial_regular h).mul differentiableAt_snd)

private theorem base_coeff (k : ℝ → ℝ) (p : C2) (i : Fin 2) :
    component (unrotated k p) i=(k (flatNorm p):ℂ)*component p i := by fin_cases i <;> rfl

private theorem unrotated_bar {k : ℝ → ℝ} {p : C2} {c : ℝ} (h : HasDerivAt k c (flatNorm p)) (d i : Fin 2) :
    wirtingerJet true d i (fderiv ℝ (unrotated k) p)=(c:ℂ)*component p d*component p i := by
  rw [←bar_component (base_regular h.differentiableAt)]
  simp only [base_coeff,bar_mul d (radial_regular h.differentiableAt) (component_diff i p),bar_radial h,
    bar_coord,mul_zero,add_zero]

private theorem unrotated_hol {k : ℝ → ℝ} {p : C2} {c : ℝ} (h : HasDerivAt k c (flatNorm p)) (i : Fin 2) :
    wirtingerJet false i i (fderiv ℝ (unrotated k) p)=
      (c:ℂ)*star (component p i)*component p i+(k (flatNorm p):ℂ) := by
  rw [hol_from_bar (base_regular h.differentiableAt)]
  have e : (fun z => star (component (unrotated k z) i))=
      fun z => (k (flatNorm z):ℂ)*star (component z i) := by funext z; simp [base_coeff,star_mul']
  rw [e,bar_mul i (g:=fun z => star (component z i)) (radial_regular h.differentiableAt)
    (Complex.conjCLE.differentiableAt.comp p (component_diff i p)),bar_radial h,bar_conj]
  simp [delta,star_mul']

private def turn : C2 →L[ℝ] C2 := (-(ContinuousLinearMap.snd ℝ ℂ ℂ)).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)

private theorem turn_zero (b : Bool) (i : Fin 2) (D : C2 →L[ℝ] C2) :
    wirtingerJet b i 0 (turn.comp D)= -wirtingerJet b i 1 D := by
  simp only [wirtingerJet,ContinuousLinearMap.comp_apply]
  change (1/2:ℂ)*(-(D (axis i)).2+sign b*(-(D (Complex.I • axis i)).2))=
    -((1/2:ℂ)*((D (axis i)).2+sign b*(D (Complex.I • axis i)).2))
  ring

private theorem turn_one (b : Bool) (i : Fin 2) (D : C2 →L[ℝ] C2) :
    wirtingerJet b i 1 (turn.comp D)=wirtingerJet b i 0 D := rfl

theorem angular_rows {k : ℝ → ℝ} {p : C2} {c : ℝ} (h : HasDerivAt k c (flatNorm p)) (Q D : ℝ) :
    hodgeRows (halfInverse Q D p) (fderiv ℝ (angularField k) p)=
      (((2*k (flatNorm p)+flatNorm p*c:ℝ):ℂ),0) := by
  have d : fderiv ℝ (angularField k) p=turn.comp (fderiv ℝ (unrotated k) p) :=
    (turn.hasFDerivAt.comp p (base_regular h.differentiableAt).hasFDerivAt).fderiv
  rw [d]
  apply Prod.ext
  · simp only [hodgeRows,turn_one,turn_zero,unrotated_hol h,sub_neg_eq_add]
    simp [component,flatNorm,Complex.normSq_eq_conj_mul_self]
    ring
  · simp only [hodgeRows,Fin.sum_univ_two,turn_one,turn_zero,unrotated_bar h,halfInverse,gram]
    simp [basis,transverse,component,star_neg,weights]
    ring

theorem flux_angular_rows {a S : ℝ} {J : ℝ → ℝ} {p : C2} {c : ℝ}
    (hp : 0<flatNorm p) (hj : HasDerivAt J c (flatNorm p)) :
    hodgeRows (physicalInverse a S p) (fderiv ℝ (angularField (fun x => J x/x^2)) p)=
      (((c/flatNorm p:ℝ):ℂ),0) := by
  let x := flatNorm p
  have h : HasDerivAt (fun y => J y/y^2) (c/x^2-2*J x/x^3) x := by
    convert hj.div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hp.ne') using 1
    all_goals first | rfl | (simp only [x, Pi.pow_apply, id_eq, Nat.cast_ofNat, pow_one]; field_simp [hp.ne']; ring)
  rw [physicalInverse,angular_rows h]
  congr 1
  push_cast
  dsimp [x]
  field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
  ring

theorem angular_pullback (k : ℝ → ℝ) (s : Bool) {p : C2} (hl : lead s p≠0) (v : C2) :
    ((if s then -1 else 1:ℂ)*(encodeFlat s p).2)*(k (radiusSq (encodeFlat s p)):ℂ)*
      (fderiv ℂ (encodeFlat s) p v).1=covPair (angularField k p) v := by
  rw [(encode_pullbacks s hl).1]
  have d₁ := hasFDerivAt_fst (𝕜:=ℂ) (p:=p)
  have d₂ := hasFDerivAt_snd (𝕜:=ℂ) (p:=p)
  cases s
  · change p.1≠0 at hl
    have d := (d₂.fun_mul ((hasDerivAt_inv hl).comp_hasFDerivAt p d₁)).prodMk (d₁.pow 2)
    rw [show fderiv ℂ (encodeFlat false) p=_ from by simpa [encodeFlat,lead,other,div_eq_mul_inv] using! d.fderiv]
    simp [encodeFlat,lead,other,angularField,unrotated,covPair]
    field_simp [hl]
  · change p.2≠0 at hl
    have d := (d₁.fun_mul ((hasDerivAt_inv hl).comp_hasFDerivAt p d₂)).prodMk (d₂.pow 2)
    rw [show fderiv ℂ (encodeFlat true) p=_ from by simpa [encodeFlat,lead,other,div_eq_mul_inv] using! d.fderiv]
    simp [encodeFlat,lead,other,angularField,unrotated,covPair]
    field_simp [hl]
    ring

end Ricci5.Kummer.RadialHodge
