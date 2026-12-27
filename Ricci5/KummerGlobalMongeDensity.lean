import Ricci5.KummerExactKahlerPerturbation
import Ricci5.KummerWedgeCoordinates
import Ricci5.KummerScalarMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The nonlinear complex Monge–Ampère density is a smooth global scalar
on the actual compact Kummer surface. Ratios of wedge squares cancel the
full real Jacobian, including the normalization of the exceptional charts. -/
noncomputable section
open Set Filter Topology Function
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric RealGeometry RadialHodge MetricRigidity

abbrev Two := C2 [⋀^Fin 2]→L[ℝ] ℝ

def formPf (B : Two) : ℝ := pf (fun u v => B ![u,v]) oriented

def baseForm (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) : Two :=
  dOne (dc (P.potential F.index)) F.parameter.val

theorem baseForm_pf (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) :
    formPf (baseForm P F)=(P.chartMatrix F.index F.parameter.val).determinant := by
  have e (v w : C2) : baseForm P F ![v,w]=(matrixPair (P.chartMatrix F.index F.parameter) v w).im := by
    rw [baseForm,fundamental_in_chart]
    generalize (F.parameter.val : C2)=p
    cases F.index with
    | window t => simp [BackgroundScale.chartMatrix,chartFrame,euclideanFrame,matrixPair,HermitianCoframe.pair]
    | cap b s => rw [BackgroundScale.chartMatrix,background_matrix_pair]; rfl
  unfold formPf
  simp_rw [e]
  simp [pf,oriented,matrixPair,Form.determinant,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem baseForm_change (P : BackgroundScale) {y : Resolved} (F G : SurfaceFrame y)
    (hf : y∈F.index.active P.S) (hg : y∈G.index.active P.S) (u v : C2) :
    baseForm P F ![u,v]=baseForm P G ![fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val u,
      fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val v] := by
  let T := G.chart ∘ F.chart.symm
  let U := F.components.symm u
  let V := F.components.symm v
  have e (w : C2) : G.components (F.components.symm w)=fderiv ℝ T F.parameter.val w := by
    rw [F.components_change G,ContinuousLinearEquiv.apply_symm_apply,
      ((chart_change_hol F G).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
    rfl
  have h := (P.metric_in_frame F hf U V).symm.trans (P.metric_in_frame G hg U V)
  dsimp only [U,V] at h
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,e,e] at h
  simpa only [baseForm,fundamental_in_chart] using congrArg Complex.im h

def densityInFrame (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y)
    (f : Resolved → ℝ) (t : ℝ) :=
  formPf (t • baseForm P F+exactKahlerChart F f)/formPf (baseForm P F)

/-- At t=1 this is half the square of ω+ddᶜf relative to ω²/2.
At t=0 it is the quadratic part alone. -/
def mongeDensity (P : BackgroundScale) (f : Resolved → ℝ) (t : ℝ) (y : Resolved) :=
  densityInFrame P (P.frame y) f t

private theorem pf_transform {A B : Two} {T : C2 →L[ℝ] C2}
    (h : ∀ u v : C2, A ![u,v]=B ![T u,T v]) :
    formPf A=T.toLinearMap.det*formPf B := by
  have e : formPf A=pf (fun a b => B ![a,b]) (T ∘ oriented) := by
    simp only [formPf,pf,h,comp_apply]
  exact e.trans (pf_under_map B T oriented)

theorem mongeDensity_in_frame (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (t : ℝ)
    {y : Resolved} (G : SurfaceFrame y) (hg : y∈G.index.active P.S) :
    mongeDensity P f t y=densityInFrame P G f t := by
  let F := P.frame y
  let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  have base (u v : C2) : baseForm P F ![u,v]=baseForm P G ![T u,T v] :=
    baseForm_change P F G (P.frame_active _) hg _ _
  have trans (u v : C2) : (t • baseForm P F+exactKahlerChart F f) ![u,v]=
      (t • baseForm P G+exactKahlerChart G f) ![T u,T v] := by
    simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
      base,exactKahler_change hf F G]
    rfl
  have nonzero {y : Resolved} (J : SurfaceFrame y) : formPf (baseForm P J)≠0 := by
    rw [baseForm_pf]; exact (Wirtinger.chart_hessian_det_pos P J.index J.parameter).ne'
  apply (div_eq_div_iff (nonzero F) (nonzero G)).mpr
  rw [pf_transform trans,pf_transform base]; ring

private theorem pf_smoothAt {H : C2 → Two} {p : C2} (h : ContDiffAt ℝ (⊤ : ℕ∞) H p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => formPf (H z)) p := by
  have e (i j : Fin 4) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => H z ![oriented i,oriented j]) p :=
    (ContinuousAlternatingMap.apply ℝ C2 ℝ ![oriented i,oriented j]).contDiff.contDiffAt.comp _ h
  exact (((e 0 1).mul (e 2 3)).sub ((e 0 2).mul (e 1 3))).add ((e 0 3).mul (e 1 2))

private def localDensity (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y)
    (f : Resolved → ℝ) (t : ℝ) (z : C2) : ℝ :=
  formPf (t • dOne (dc (P.potential F.index)) z+dOne (dc (inCoordinates F f)) z)/
    formPf (dOne (dc (P.potential F.index)) z)

private theorem localDensity_smooth (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y)
    {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (t : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (localDensity P F f t) F.parameter.val := by
  let A := dOne (dc (P.potential F.index))
  let B := dOne (dc (inCoordinates F f))
  have sa : ContDiffAt ℝ (⊤ : ℕ∞) A F.parameter.val :=
    dOne_smoothAt (dc_smooth (P.potential_smooth F.index)).contDiffAt
  have sb : ContDiffAt ℝ (⊤ : ℕ∞) B F.parameter.val :=
    dOne_smoothAt (dc_smooth_at_point (smooth_inCoordinates hf F))
  have hzero : formPf (A F.parameter.val)≠0 := by
    change formPf (baseForm P F)≠0
    rw [baseForm_pf]; exact (Wirtinger.chart_hessian_det_pos P F.index F.parameter).ne'
  exact (pf_smoothAt ((contDiffAt_const (c:=t)).smul sa |>.add sb)).div (pf_smoothAt sa) hzero

private theorem localDensity_on_chart (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y)
    {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (t : ℝ)
    {w : Resolved} (hw : w∈F.chart.source) (ha : w∈F.index.active P.S) :
    mongeDensity P f t w=localDensity P F f t (F.chart w) := by
  letI : Nonempty F.index.domain := ⟨F.parameter⟩
  obtain ⟨q,hq⟩ := F.index.source_rep hw
  let G : SurfaceFrame w := ⟨F.index,q,hq⟩
  rw [mongeDensity_in_frame P hf t G ha]
  have ep : F.chart w=q.val := G.value
  rw [ep]
  rfl

theorem mongeDensity_smooth (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (t : ℝ) :
    ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) (mongeDensity P f t) := by
  intro y
  let F := P.frame y
  have hs := localDensity_smooth P F hf t
  have chartS := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)
  have atChart : ContDiffAt ℝ (⊤ : ℕ∞) (localDensity P F f t) (F.chart y) := F.value.symm ▸ hs
  apply (atChart.contMDiffAt.comp y chartS).congr_of_eventuallyEq
  filter_upwards [F.chart.open_source.mem_nhds F.in_source,(F.index.active_open P.S).mem_nhds (P.frame_active y)] with w hw ha
  exact localDensity_on_chart P F hf t hw ha

end Ricci5.Kummer.Forms
