import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Ricci5.KummerGlobalMongeDensity
import Ricci5.KummerRealVolumeChart

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Linearization and exact quadratic remainder of the nonlinear scalar
density on the resolved Kummer surface, in its actual Kähler coordinates. -/
noncomputable section
open Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric RealGeometry RadialHodge MetricRigidity

def formPfCross (A B : Two) : ℝ := formPf (A+B)-formPf A-formPf B

theorem pf_polynomial (A B : Two) (s t : ℝ) :
    formPf (s • A+t • B)=s^2*formPf A+s*t*formPfCross A B+t^2*formPf B := by
  simp [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply]
  ring

/-- The coefficient of the first power of a potential perturbation. -/
def mongeLinear (P : BackgroundScale) (f : Resolved → ℝ) (y : Resolved) :=
  mongeDensity P f 1 y-1-mongeDensity P f 0 y

theorem mongeLinear_smooth (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) :
    ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) (mongeLinear P f) :=
  ((mongeDensity_smooth P hf 1).sub contMDiff_const).sub (mongeDensity_smooth P hf 0)

theorem ddc_at {f : C2 → ℝ} {p : C2} (h : ContDiffAt ℝ (⊤ : ℕ∞) f p) (u v : C2) :
    dOne (dc f) p ![u,v] =
      ((fderiv ℝ (fderiv ℝ f) p v) (Complex.I • u) -
       (fderiv ℝ (fderiv ℝ f) p u) (Complex.I • v))/4 := by
  let J := ContinuousLinearMap.lsmul ℝ ℂ Complex.I (E:=C2)
  let L := (-(1/4:ℝ)) • (ContinuousLinearMap.compL ℝ C2 C2 ℝ).flip J
  have df := (h.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).differentiableAt (by decide)
  have de : fderiv ℝ (dc f) p = L.comp (fderiv ℝ (fderiv ℝ f) p) := (L.hasFDerivAt.comp p df.hasFDerivAt).fderiv
  rw [dOne_apply ((dc_smooth_at_point h).differentiableAt (by simp)),de]
  simp [L,J]; ring

theorem exactKahler_scale {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f)
    {y : Resolved} (F : SurfaceFrame y) (t : ℝ) : exactKahlerChart F (fun w => t*f w)=t • exactKahlerChart F f := by
  let h := inCoordinates F f
  let p := F.parameter.val
  have sh := smooth_inCoordinates hf F
  have sc := (contDiffAt_const (c:=t)).mul sh
  have D : fderiv ℝ (fun q => t*h q) =ᶠ[𝓝 p] fun q => t • fderiv ℝ h q := by
    have near := (sh.of_le (show (1:WithTop ℕ∞)≤(⊤:ℕ∞) by simp)).eventually (by decide)
    filter_upwards [near] with q hq
    exact (hq.differentiableAt (by norm_num)).hasFDerivAt.const_smul t |>.fderiv
  have dd := D.fderiv_eq (𝕜:=ℝ)
  have hdh := (sh.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).differentiableAt (by decide)
  have scd : fderiv ℝ (fun q => t • fderiv ℝ h q) p=t • fderiv ℝ (fderiv ℝ h) p :=
    (hdh.hasFDerivAt.const_smul t).fderiv
  rw [scd] at dd
  apply ContinuousAlternatingMap.ext
  intro v
  rw [show v=![v 0,v 1] by funext j; fin_cases j <;> rfl]
  change dOne (dc (fun q => t*h q)) p _=_
  rw [ddc_at sc,ContinuousAlternatingMap.smul_apply]
  change _=t*dOne (dc h) p _
  rw [ddc_at sh,dd]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]; ring

private theorem base_nonzero (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) :
    formPf (baseForm P F)≠0 := by
  rw [baseForm_pf]; exact (Wirtinger.chart_hessian_det_pos P F.index F.parameter).ne'

theorem mongeLinear_in_frame (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) {y : Resolved} (F : SurfaceFrame y)
    (ha : y∈F.index.active P.S) : mongeLinear P f y=formPfCross (baseForm P F) (exactKahlerChart F f)/formPf (baseForm P F) := by
  unfold mongeLinear
  rw [mongeDensity_in_frame P hf 1 F ha,mongeDensity_in_frame P hf 0 F ha]
  simp only [densityInFrame,one_smul,zero_smul,zero_add,formPfCross]
  field_simp [base_nonzero P F]

/-- Pointwise exact, for every real parameter, rather than an asymptotic
Taylor bound. Both coefficient functions are smooth on the whole surface. -/
theorem mongeDensity_polynomial (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (s t : ℝ) (y : Resolved) :
    mongeDensity P (fun w => t*f w) s y=s^2+s*t*mongeLinear P f y+t^2*mongeDensity P f 0 y := by
  let F := P.frame y
  rw [mongeLinear_in_frame P hf F (P.frame_active _)]
  change formPf (s • baseForm P F+exactKahlerChart F (fun w => t*f w))/formPf (baseForm P F)=
    s^2+s*t*(formPfCross (baseForm P F) (exactKahlerChart F f)/formPf (baseForm P F))+
      t^2*(formPf ((0:ℝ) • baseForm P F+exactKahlerChart F f)/formPf (baseForm P F))
  rw [exactKahler_scale hf F,pf_polynomial,zero_smul,zero_add]
  field_simp [base_nonzero P F] <;> ring

theorem variation_mongeDensity (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (y : Resolved) :
    HasDerivAt (fun t : ℝ => mongeDensity P (fun w => t*f w) 1 y) (mongeLinear P f y) 0 := by
  have eqn : (fun t : ℝ => mongeDensity P (fun w => t*f w) 1 y)=
      fun t => 1+t*mongeLinear P f y+t^2*mongeDensity P f 0 y := by
    funext t; simp [mongeDensity_polynomial P hf]
  rw [eqn]
  simpa [Pi.add_def,Function.id_def] using ((((hasDerivAt_id (0:ℝ)).mul_const (mongeLinear P f y)).const_add 1).add
    (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (mongeDensity P f 0 y)))

end Ricci5.Kummer.Forms
