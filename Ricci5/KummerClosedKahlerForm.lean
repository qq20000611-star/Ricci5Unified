import Ricci5.KummerExteriorCalculus
import Ricci5.KummerKahlerBackground

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The fundamental two-form of the actual Hermitian background is a closed
real differential form. Its local primitive is -dΦ ∘ I / 4 in the
normalization of the project's Levi form. -/
noncomputable section
open Function ContinuousAlternatingMap
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric

private def J : C2 →L[ℝ] C2 := ContinuousLinearMap.lsmul ℝ ℂ Complex.I

private def dcOp : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 →L[ℝ] ℝ) :=
  (-(1/4:ℝ)) • (ContinuousLinearMap.compL ℝ C2 C2 ℝ).flip J

def dc (Φ : C2 → ℝ) : One C2 ℝ := fun x => dcOp (fderiv ℝ Φ x)

theorem dc_smooth {Φ : C2 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    ContDiff ℝ (⊤ : ℕ∞) (dc Φ) :=
  dcOp.contDiff.comp (h.fderiv_right (by simp))

private theorem second_line {Φ : C2 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) Φ) (p v : C2) :
    deriv (deriv (fun t : ℝ => Φ (p+t • v))) 0 = (fderiv ℝ (fderiv ℝ Φ) p v) v := by
  let line := fun t : ℝ => p+t • v
  have hl (t : ℝ) : HasDerivAt line v t := by
    simpa only [line,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add p
  have h₁ : deriv (fun t : ℝ => Φ (line t))=fun t => fderiv ℝ Φ (line t) v := by
    funext t
    exact ((h.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  let ev := (ContinuousLinearMap.apply ℝ ℝ) v
  have hD : Differentiable ℝ (fderiv ℝ Φ) :=
    (h.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).differentiable (by decide)
  have he := (ev.hasFDerivAt.comp (line 0) (hD _).hasFDerivAt).comp_hasDerivAt 0 (hl 0)
  change deriv (deriv (fun t : ℝ => Φ (line t))) 0=_
  rw [h₁]
  simpa [line,ev,Function.comp_def] using he.deriv

theorem lineLevi_hessian {Φ : C2 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) Φ) (p v : C2) :
    lineLevi Φ p v=((fderiv ℝ (fderiv ℝ Φ) p v) v +
      (fderiv ℝ (fderiv ℝ Φ) p (Complex.I • v)) (Complex.I • v))/4 := by
  rw [lineLevi,second_line h,second_line h]

theorem ddc_apply {Φ : C2 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) Φ) (p u v : C2) :
    dOne (dc Φ) p ![u,v] =
      ((fderiv ℝ (fderiv ℝ Φ) p v) (Complex.I • u) -
       (fderiv ℝ (fderiv ℝ Φ) p u) (Complex.I • v))/4 := by
  have hd := ((h.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).differentiable (by decide) p).hasFDerivAt
  rw [dOne_apply ((dc_smooth h).differentiable (by norm_num) p),
    show fderiv ℝ (dc Φ) p = _ from (dcOp.hasFDerivAt.comp p hd).fderiv]
  simp [dcOp,J]
  ring

theorem ddc_polarization {Φ : C2 → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) Φ) (p u v : C2) :
    dOne (dc Φ) p ![u,v] = (lineLevi Φ p (u-Complex.I • v)-lineLevi Φ p (u+Complex.I • v))/4 := by
  let D := fderiv ℝ (fderiv ℝ Φ) p
  have hs (a b : C2) : D a b=D b a :=
    (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b
  rw [ddc_apply h,lineLevi_hessian h,lineLevi_hessian h]
  change (D v (Complex.I • u)-D u (Complex.I • v))/4=_
  simp only [← show D = fderiv ℝ (fderiv ℝ Φ) p from rfl]
  simp only [smul_add,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,map_sub,map_add,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,map_neg,ContinuousLinearMap.neg_apply]
  rw [hs (Complex.I • v) u,hs (Complex.I • u) v]
  ring

/-- Identity on arbitrary pairs of real tangent vectors in every chart. -/
theorem fundamental_in_chart (P : BackgroundScale) (i : ChartIndex) (p u v : C2) :
    dOne (dc (P.potential i)) p ![u,v]=((chartFrame P.a P.S i p).pair u v).im := by
  let H := chartFrame P.a P.S i p
  have h := congrArg Complex.im (H.polarization u v)
  simp [Complex.mul_im] at h
  rw [ddc_polarization (P.potential_smooth i),P.potential_realizes_energy,P.potential_realizes_energy,
    ←chartFrame_square,←chartFrame_square]
  change (H.square (u-Complex.I • v)-H.square (u+Complex.I • v))/4=(H.pair u v).im
  linarith only [h]

theorem fundamental_closed (P : BackgroundScale) (i : ChartIndex) :
    extDeriv (dOne (dc (P.potential i))) = 0 :=
  funext fun _ => dOne_closed (dc_smooth (P.potential_smooth i)).contDiffAt

end Ricci5.Kummer.Forms
