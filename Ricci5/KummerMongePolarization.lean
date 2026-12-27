import Ricci5.KummerMongeVariation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Polarization of the actual global Kummer determinant. This identity
keeps all mixed terms when a second Poisson correction is added. -/
noncomputable section
open Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric RealGeometry RadialHodge MetricRigidity

theorem exactKahler_add {f g : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f)
    (hg : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) g) {y : Resolved} (F : SurfaceFrame y) :
    exactKahlerChart F (fun z => f z+g z)=exactKahlerChart F f+exactKahlerChart F g := by
  let u := inCoordinates F f
  let v := inCoordinates F g
  let p := F.parameter.val
  have su : ContDiffAt ℝ (⊤ : ℕ∞) u p := smooth_inCoordinates hf F
  have sv : ContDiffAt ℝ (⊤ : ℕ∞) v p := smooth_inCoordinates hg F
  have near (w : C2 → ℝ) (sw : ContDiffAt ℝ (⊤ : ℕ∞) w p) :
      ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ w q :=
    ((sw.of_le (show (1:WithTop ℕ∞)≤(⊤:ℕ∞) by simp)).eventually (by decide)).mono
      (fun _ h => h.differentiableAt (by norm_num))
  have df : fderiv ℝ (fun q => u q+v q)=ᶠ[𝓝 p] (fun q => fderiv ℝ u q+fderiv ℝ v q) := by
    filter_upwards [near u su,near v sv] with q hu hv using (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv
  have diff (w : C2 → ℝ) (hw : ContDiffAt ℝ (⊤ : ℕ∞) w p) :
      DifferentiableAt ℝ (fderiv ℝ w) p :=
    (hw.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).differentiableAt (by norm_num)
  have D := (df.fderiv_eq (𝕜:=ℝ)).trans
    (((diff u su).hasFDerivAt.add (diff v sv).hasFDerivAt).fderiv)
  apply ContinuousAlternatingMap.ext
  intro w
  rw [show w=![w 0,w 1] by funext j; fin_cases j <;> rfl]
  change dOne (dc (fun q => u q+v q)) p _=_
  rw [ddc_at (su.add sv),ContinuousAlternatingMap.add_apply]
  change _=dOne (dc u) p _+dOne (dc v) p _
  rw [ddc_at su,ddc_at sv,D]
  simp only [_root_.add_apply]; ring

def mixedDensity (P : BackgroundScale) (f g : Resolved → ℝ) (y : Resolved) :=
  mongeDensity P (fun z => f z+g z) 0 y-mongeDensity P f 0 y-mongeDensity P g 0 y

theorem mixedDensity_smooth (P : BackgroundScale) {f g : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f)
    (hg : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) g) :
    ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) (mixedDensity P f g) :=
  ((mongeDensity_smooth P (hf.add hg) 0).sub (mongeDensity_smooth P hf 0)).sub (mongeDensity_smooth P hg 0)

private theorem pf_three (A B D : Two) (s t u : ℝ) :
    formPf (s • A+(t • B+u • D))=
      s^2*formPf A+s*t*formPfCross A B+s*u*formPfCross A D+
        t^2*formPf B+t*u*formPfCross B D+u^2*formPf D := by
  simp [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply]
  ring

theorem monge_two_potentials (P : BackgroundScale) {f g : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f)
    (hg : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) g) (s t u : ℝ) (y : Resolved) :
    mongeDensity P (fun z => t*f z+u*g z) s y =
      s^2+s*t*mongeLinear P f y+s*u*mongeLinear P g y+
      t^2*mongeDensity P f 0 y+t*u*mixedDensity P f g y+u^2*mongeDensity P g 0 y := by
  let F := P.frame y
  let A := baseForm P F
  let B := exactKahlerChart F f
  let D := exactKahlerChart F g
  have ht : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) (fun z => t*f z) := (show ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => t*x) by fun_prop).contMDiff.comp hf
  have hu : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) (fun z => u*g z) := (show ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => u*x) by fun_prop).contMDiff.comp hg
  have nz : formPf A≠0 := by rw [show A=baseForm P F from rfl,baseForm_pf]; exact (Wirtinger.chart_hessian_det_pos P _ _).ne'
  rw [mongeLinear_in_frame P hf F (P.frame_active _),mongeLinear_in_frame P hg F (P.frame_active _)]
  unfold mixedDensity mongeDensity densityInFrame
  rw [exactKahler_add ht hu,exactKahler_scale hf,exactKahler_scale hg,exactKahler_add hf hg]
  simp only [zero_smul,zero_add]
  change formPf (s • A+(t • B+u • D))/formPf A=_
  rw [pf_three]
  change _=s^2+s*t*(formPfCross A B/formPf A)+s*u*(formPfCross A D/formPf A)+
    t^2*(formPf B/formPf A)+t*u*(formPf (B+D)/formPf A-formPf B/formPf A-formPf D/formPf A)+u^2*(formPf D/formPf A)
  dsimp only [formPfCross]
  field_simp [nz] <;> ring

end Ricci5.Kummer.Forms
