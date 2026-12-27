import Ricci5.KummerClosedKahlerForm
import Ricci5.KummerScalarCoordinates
import Ricci5.KummerRealTangent

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Naturality of the exact Kähler perturbation d dᶜf on the real surface.
The local changes of coordinate are holomorphic before their derivatives
are restricted to real scalars. -/
noncomputable section
open Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm RealGeometry RadialHodge

theorem dc_eval (Φ : C2 → ℝ) (x v : C2) :
    dc Φ x v= -(1/4:ℝ)*fderiv ℝ Φ x (Complex.I • v) := rfl

theorem dc_smooth_at_point {Φ : C2 → ℝ} {p : C2} (h : ContDiffAt ℝ (⊤ : ℕ∞) Φ p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (dc Φ) p :=
  ((-(1/4:ℝ)) • (ContinuousLinearMap.compL ℝ C2 C2 ℝ).flip
    (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)).contDiff.contDiffAt.comp p (h.fderiv_right (by simp))

theorem dc_germ_pull {T : C2 → C2} {p : C2} {f g : C2 → ℝ}
    (hT : ContDiffAt ℂ ⊤ T p) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g (T p))
    (he : f =ᶠ[𝓝 p] g ∘ T) : dc f =ᶠ[𝓝 p] pullOne T (dc g) := by
  have Ta := (hT.of_le (show (1:WithTop ℕ∞)≤⊤ from le_top)).eventually (by decide)
  have ga := (hg.of_le (show (1:WithTop ℕ∞)≤(⊤ : ℕ∞) by simp)).eventually (by decide)
  filter_upwards [he.fderiv (𝕜:=ℝ),Ta,hT.continuousAt.tendsto.eventually ga] with x hx ht hg'
  have D := ht.differentiableAt (by norm_num)
  have rel := D.fderiv_restrictScalars ℝ
  apply ContinuousLinearMap.ext
  intro v
  rw [dc_eval,hx,fderiv_comp x (hg'.differentiableAt (by norm_num)) (D.restrictScalars ℝ),
    ContinuousLinearMap.comp_apply,rel]
  change _=dc g (T x) (fderiv ℝ T x v)
  rw [dc_eval,rel]
  change _= -(1/4:ℝ)*fderiv ℝ g (T x) (Complex.I • fderiv ℂ T x v)
  rw [show ((fderiv ℂ T x).restrictScalars ℝ) (Complex.I • v)=Complex.I • fderiv ℂ T x v from
    (fderiv ℂ T x).map_smul _ v]

theorem ddc_germ_pull {T : C2 → C2} {p : C2} {f g : C2 → ℝ}
    (hT : ContDiffAt ℂ ⊤ T p) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g (T p))
    (he : f =ᶠ[𝓝 p] g ∘ T) (u v : C2) :
    dOne (dc f) p ![u,v]=dOne (dc g) (T p) ![fderiv ℝ T p u,fderiv ℝ T p v] := by
  have eqn : asOne (dc f) =ᶠ[𝓝 p] asOne (pullOne T (dc g)) :=
    (dc_germ_pull hT hg he).mono fun x hx => congrArg (fun H : C2 →L[ℝ] ℝ =>
      ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=C2) (F:=ℝ) (0 : Fin 1) H) hx
  have de := eqn.extDeriv_eq
  change dOne (dc f) p=dOne (pullOne T (dc g)) p at de
  rw [de,dOne_pull ((hT.restrict_scalars ℝ).of_le le_top) (dc_smooth_at_point hg)]

theorem smooth_inCoordinates {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) {y : Resolved} (F : SurfaceFrame y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (inCoordinates F f) F.parameter.val := by
  have ht : F.parameter.val∈F.chart.target := F.value ▸ F.chart.map_source F.in_source
  have df := (realChart_symm_smooth F).contMDiffAt (F.chart.open_target.mem_nhds ht)
  exact (hf.contMDiffAt.comp F.parameter.val df).contDiffAt

def exactKahlerChart {y : Resolved} (F : SurfaceFrame y) (f : Resolved → ℝ) :=
  dOne (dc (inCoordinates F f)) F.parameter.val

theorem exactKahler_change {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) {y : Resolved} (F G : SurfaceFrame y) (u v : C2) :
    exactKahlerChart F f ![u,v] = exactKahlerChart G f
      ![fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val u,
        fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val v] := by
  have ht := chart_change_hol F G
  have hg := smooth_inCoordinates hf G
  rw [←transition_value F G] at hg
  simpa only [exactKahlerChart,transition_value F G] using
    ddc_germ_pull ht hg (change_coordinates F G f) u v

end Ricci5.Kummer.Forms
