import Ricci5.EguchiHansonLimitRigidity
import Ricci5.KummerAnnularInverse
import Mathlib.Analysis.Normed.Module.RCLike.Extend

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The sharp pointwise dual bound, characterized by testing on every
tangent vector. This characterization is unchanged by chart changes. -/
noncomputable section
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric HodgeAffine

abbrev OneForm := (y : Resolved) → SurfaceTangent y →L[ℂ] ℂ

def ofRealForm (u : (y : Resolved) → SurfaceTangent y →L[ℝ] ℝ) : OneForm := fun y =>
  StrongDual.extendRCLike (𝕜:=ℂ) (u y)

theorem real_part (u : (y : Resolved) → SurfaceTangent y →L[ℝ] ℝ) (y : Resolved) (v : SurfaceTangent y) :
    (ofRealForm u y v).re=u y v := by
  exact StrongDual.re_extendRCLike_apply (𝕜:=ℂ) (u y) v

def coefficients (F : C2 →L[ℂ] ℂ) : C2 := (F (1,0),F (0,1))

theorem coefficients_eval (F : C2 →L[ℂ] ℂ) (v : C2) : covPair (coefficients F) v=F v := by
  have e : v=v.1 • ((1,0):C2)+v.2 • ((0,1):C2) := by ext <;> simp
  conv_rhs => rw [e,map_add,map_smul,map_smul]
  simp only [coefficients,covPair,smul_eq_mul]
  ring

def chartCoeffs {y : Resolved} (F : SurfaceFrame y) (u : SurfaceTangent y →L[ℂ] ℂ) : C2 :=
  coefficients (u.comp F.components.symm.toContinuousLinearMap)

theorem chart_eval {y : Resolved} (F : SurfaceFrame y) (u : SurfaceTangent y →L[ℂ] ℂ) (v : C2) :
    covPair (chartCoeffs F u) v=u (F.components.symm v) := coefficients_eval _ v

theorem chart_change {y : Resolved} (F G : SurfaceFrame y) (u : SurfaceTangent y →L[ℂ] ℂ) (v : C2) :
    covPair (chartCoeffs G u) (fderiv ℂ (G.chart ∘ F.chart.symm) F.parameter.val v)=covPair (chartCoeffs F u) v := by
  have H := F.components_change G (F.components.symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at H
  rw [←H,chart_eval,chart_eval,ContinuousLinearEquiv.symm_apply_apply]

def diagonal (A B : ℝ) (v : C2) := A*Complex.normSq v.1+B*Complex.normSq v.2

private theorem weighted_lagrange {A B : ℝ} (hA : 0<A) (hB : 0<B) (w v : C2) :
    (diagonal A⁻¹ B⁻¹ w*diagonal A B v-Complex.normSq (covPair w v))*(A*B)=
      Complex.normSq ((B:ℂ)*star w.1*v.2-(A:ℂ)*star w.2*v.1) := by
  simp [diagonal,covPair,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im]
  field_simp [hA.ne',hB.ne']
  ring

theorem diagonal_test {A B : ℝ} (hA : 0<A) (hB : 0<B) (w v : C2) :
    Complex.normSq (covPair w v)≤diagonal A⁻¹ B⁻¹ w*diagonal A B v := by
  have he := weighted_lagrange hA hB w v
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (he ▸ Complex.normSq_nonneg _) (mul_pos hA hB))

theorem diagonal_optimal {A B M : ℝ} (hA : 0<A) (hB : 0<B) (hM : 0≤M) (w : C2) :
    (∀ v, Complex.normSq (covPair w v)≤M*diagonal A B v) ↔ diagonal A⁻¹ B⁻¹ w≤M := by
  constructor
  · intro H
    let v : C2 := ((A⁻¹:ℝ) • star w.1,(B⁻¹:ℝ) • star w.2)
    have pair : covPair w v=(diagonal A⁻¹ B⁻¹ w:ℂ) := by
      simp only [v,covPair,diagonal,Complex.ofReal_add,Complex.ofReal_mul,Complex.real_smul,Complex.normSq_eq_conj_mul_self]
      change _=(A⁻¹:ℝ)* (star w.1*w.1)+(B⁻¹:ℝ)*(star w.2*w.2)
      ring
    have en : diagonal A B v=diagonal A⁻¹ B⁻¹ w := by
      simp [v,diagonal,Complex.real_smul,Complex.normSq_ofReal]
      field_simp [hA.ne',hB.ne']
    have bound := H v
    rw [pair,en,Complex.normSq_ofReal] at bound
    by_cases h : 0<diagonal A⁻¹ B⁻¹ w
    · exact (mul_le_mul_iff_left₀ h).mp bound
    · exact (le_of_not_gt h).trans hM
  · intro h v
    exact (diagonal_test hA hB w v).trans (mul_le_mul_of_nonneg_right h
      (add_nonneg (mul_nonneg hA.le (Complex.normSq_nonneg _)) (mul_nonneg hB.le (Complex.normSq_nonneg _))))

def capDual (Q D : ℝ) (p w : C2) :=
  diagonal (Q/(CapMetric.weight p.1)^2)⁻¹ (D/(4*Q))⁻¹ (HodgeOverlap.toCoframe p w)

private theorem coframe_surj (p : C2) : Function.Surjective (fun v : C2 => (v.1,vertical p v)) := by
  rintro ⟨x,y⟩
  have hn := Complex.ofReal_ne_zero.mpr (CapMetric.weight_pos p.1).ne'
  refine ⟨(x,(y-coefficient p*x)/(CapMetric.weight p.1:ℂ)),Prod.ext rfl ?_⟩
  change (CapMetric.weight p.1:ℂ)*((y-coefficient p*x)/(CapMetric.weight p.1:ℂ))+coefficient p*x=y
  field_simp [hn]
  ring

theorem cap_optimal {Q D M : ℝ} (hQ : 0<Q) (hD : 0<D) (hM : 0≤M) (p w : C2) :
    (∀ v, Complex.normSq (covPair w v)≤M*energy Q D p v) ↔ capDual Q D p w≤M := by
  let u:=HodgeOverlap.toCoframe p w
  let A:=Q/(CapMetric.weight p.1)^2
  let B:=D/(4*Q)
  have hA : 0<A := div_pos hQ (sq_pos_of_pos (CapMetric.weight_pos _))
  have hB : 0<B := div_pos hD (mul_pos (by norm_num) hQ)
  have pair (v : C2) : covPair w v=covPair u (v.1,vertical p v) := (HodgeOverlap.coframe_eval p w v).symm
  rw [show capDual Q D p w=diagonal A⁻¹ B⁻¹ u from rfl,←diagonal_optimal hA hB hM]
  constructor
  · intro H z
    obtain ⟨v,rfl⟩ := coframe_surj p z
    rw [←pair]; exact H v
  · intro H v; rw [pair]; exact H (v.1,vertical p v)

theorem unit_dual (p w : C2) : capDual (EHMaximum.Q 1 p) 1 p w=HodgeOverlap.affineDualSquare 1 p w := by
  simp [capDual,diagonal,HodgeOverlap.affineDualSquare,EHMaximum.dualSquare,div_eq_mul_inv]

theorem flat_optimal {M : ℝ} (hM : 0≤M) (w : C2) :
    (∀ v, Complex.normSq (covPair w v)≤M*flatNorm v) ↔ flatNorm w≤M := by
  simpa [diagonal,flatNorm] using (diagonal_optimal (A:=1) (B:=1) (by norm_num) (by norm_num) hM w)

def chartDual (P : BackgroundScale) (i : ChartIndex) (p w : C2) : ℝ := match i with
  | .window _ => flatNorm w
  | .cap _ _ => capDual (capQ P.a P.S p) (capD P.a P.S p) p w

theorem chartDual_nonneg (P : BackgroundScale) (i : ChartIndex) (p w : C2) : 0≤chartDual P i p w := by
  cases i with
  | window => exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  | cap =>
    have hq := capQ_pos P.ha P.hS p
    have hd := capD_pos P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small p
    exact add_nonneg (mul_nonneg (inv_nonneg.mpr (div_nonneg hq.le (sq_nonneg _))) (Complex.normSq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr (div_nonneg hd.le (mul_nonneg (by norm_num) hq.le))) (Complex.normSq_nonneg _))

theorem frame_optimal (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) (hf : y∈F.index.active P.S)
    (u : SurfaceTangent y →L[ℂ] ℂ) {M : ℝ} (hM : 0≤M) :
    (∀ v, Complex.normSq (u v)≤M*P.energy y v) ↔ chartDual P F.index F.parameter (chartCoeffs F u)≤M := by
  have H : (∀ v, Complex.normSq (u v)≤M*P.energy y v) ↔
      ∀ v, Complex.normSq (covPair (chartCoeffs F u) v)≤M*F.index.background P.a P.S F.parameter v := by
    constructor
    · intro h v
      have e := P.energy_in_frame F hf (F.components.symm v)
      rw [ContinuousLinearEquiv.apply_symm_apply] at e
      rw [chart_eval,←e]; exact h _
    · intro h v
      rw [P.energy_in_frame F hf]
      have H' := h (F.components v)
      rwa [chart_eval,ContinuousLinearEquiv.symm_apply_apply] at H'
  rw [H]
  generalize F.parameter.val=p
  generalize chartCoeffs F u=w
  cases F.index with
  | window => exact flat_optimal hM _
  | cap => exact cap_optimal (capQ_pos P.ha P.hS _) (capD_pos P.hS cutoffDerivativeBound_spec.1
      cutoffDerivativeBound_spec.2 P.small _) hM _ _

def dualSquare (P : BackgroundScale) (y : Resolved) (u : SurfaceTangent y →L[ℂ] ℂ) :=
  chartDual P (P.frame y).index (P.frame y).parameter (chartCoeffs (P.frame y) u)

theorem dual_nonneg (P : BackgroundScale) (y : Resolved) (u : SurfaceTangent y →L[ℂ] ℂ) : 0≤dualSquare P y u :=
  chartDual_nonneg _ _ _ _

theorem dual_test (P : BackgroundScale) (y : Resolved) (u : SurfaceTangent y →L[ℂ] ℂ) {M : ℝ} (hM : 0≤M) :
    dualSquare P y u≤M ↔ ∀ v, Complex.normSq (u v)≤M*P.energy y v := (frame_optimal P _ (P.frame_active y) u hM).symm

theorem dual_in_frame (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) (hf : y∈F.index.active P.S)
    (u : SurfaceTangent y →L[ℂ] ℂ) : dualSquare P y u=chartDual P F.index F.parameter (chartCoeffs F u) :=
  le_antisymm ((dual_test _ _ _ (chartDual_nonneg _ _ _ _)).mpr ((frame_optimal _ _ hf _ (chartDual_nonneg _ _ _ _)).mpr le_rfl))
    ((frame_optimal _ _ hf _ (dual_nonneg _ _ _)).mp ((dual_test _ _ _ (dual_nonneg _ _ _)).mp le_rfl))

end Ricci5.Kummer.FibreWeight
