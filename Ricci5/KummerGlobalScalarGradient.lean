import Ricci5.KummerWeakScalarInverse
import Ricci5.KummerRadialPotential

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Each globally defined smooth complex scalar has a unique smooth (1,0)
differential in the actual Kummer cotangent bundle. The weak scalar solver
therefore tests against all smooth scalar functions on the resolution. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric FibreWeight Concentration Wirtinger

def ScalarSmooth (f : Resolved → ℂ) : Prop :=
  ∀ i : ChartIndex, ContDiffOn ℝ (⊤ : ℕ∞) (chartValue i f) i.domain

theorem chart_germ {y : Resolved} (F : SurfaceFrame y) (f : Resolved → ℂ) :
    chartValue F.index f =ᶠ[𝓝 F.parameter.val] f ∘ F.chart.symm := by
  letI : Nonempty F.index.domain := ⟨F.parameter⟩
  filter_upwards [F.index.domain_open.mem_nhds F.parameter.property] with p hp
  change chartValue F.index f p=f (F.index.chart.symm p)
  simp only [chartValue,dif_pos hp,F.index.chart_symm_param ⟨p,hp⟩]

private theorem chartValue_change {y : Resolved} (F G : SurfaceFrame y) (f : Resolved → ℂ) :
    chartValue F.index f =ᶠ[𝓝 F.parameter.val] chartValue G.index f ∘ (G.chart ∘ F.chart.symm) := by
  have tr := (RadialHodge.chart_change_hol F G).continuousAt
  have eqn := chart_germ G f
  rw [←RadialHodge.transition_value F G] at eqn
  have rhs := tr.tendsto.eventually eqn
  have ht : F.parameter.val∈F.chart.target := F.value ▸ F.chart.map_source F.in_source
  have hh : F.chart.symm F.parameter.val=y := by rw [←F.value,F.chart.left_inv F.in_source]
  have hs : F.chart.symm F.parameter.val∈G.chart.source := by rw [hh]; exact G.in_source
  filter_upwards [chart_germ F f,rhs,(F.chart.symm.continuousAt ht).preimage_mem_nhds
      (G.chart.open_source.mem_nhds hs)] with p h₁ h₂ hp
  change chartValue G.index f (G.chart (F.chart.symm p))=f (G.chart.symm (G.chart (F.chart.symm p))) at h₂
  simpa only [comp_apply,G.chart.left_inv hp] using h₁.trans (by simpa only [comp_apply,G.chart.left_inv hp] using h₂.symm)

private def derivative (P : BackgroundScale) (f : Resolved → ℂ) (y : Resolved) : SurfaceTangent y →L[ℝ] ℂ :=
  let F := P.frame y
  (fderiv ℝ (chartValue F.index f) F.parameter.val).comp (F.components.toContinuousLinearMap.restrictScalars ℝ)

theorem derivative_in_frame (P : BackgroundScale) {f : Resolved → ℂ} (hf : ScalarSmooth f)
    {y : Resolved} (F : SurfaceFrame y) (v : SurfaceTangent y) :
    derivative P f y v=fderiv ℝ (chartValue F.index f) F.parameter.val (F.components v) := by
  let G := P.frame y
  have hg := ((hf G.index).contDiffAt (G.index.domain_open.mem_nhds G.parameter.property)).differentiableAt (by simp)
  have hd := (RadialHodge.chart_change_hol F G).differentiableAt (by simp)
  rw [←RadialHodge.transition_value F G] at hg
  have he := (chartValue_change F G f).fderiv_eq (𝕜:=ℝ)
  rw [he,(hg.hasFDerivAt.comp _ (hd.hasFDerivAt.restrictScalars ℝ)).fderiv,
    ContinuousLinearMap.comp_apply,RadialHodge.transition_value F G]
  change _=fderiv ℝ (chartValue G.index f) G.parameter.val
    ((fderiv ℂ (G.chart ∘ F.chart.symm) F.parameter.val) (F.components v))
  rw [←F.components_change G]
  rfl

def scalarGradient (P : BackgroundScale) (f : Resolved → ℂ) : OneForm :=
  (1/2:ℂ) • ((ofRealForm (fun y => Complex.reCLM.comp (derivative P f y)))+
    Complex.I • ofRealForm (fun y => Complex.imCLM.comp (derivative P f y)))

theorem scalarGradient_apply (P : BackgroundScale) {f : Resolved → ℂ} (hf : ScalarSmooth f)
    {y : Resolved} (F : SurfaceFrame y) (v : SurfaceTangent y) :
    let D := fderiv ℝ (chartValue F.index f) F.parameter.val
    scalarGradient P f y v=(D (F.components v)-Complex.I*D (Complex.I • F.components v))/2 := by
  let D := derivative P f y
  change (1/2:ℂ)*(((D v).re:ℂ)-Complex.I*((D (Complex.I • v)).re:ℂ)+
    Complex.I*(((D v).im:ℂ)-Complex.I*((D (Complex.I • v)).im:ℂ)))=_
  have alg (a b : ℂ) : (1/2:ℂ)*((a.re:ℂ)-Complex.I*(b.re:ℂ)+
      Complex.I*((a.im:ℂ)-Complex.I*(b.im:ℂ)))=(a-Complex.I*b)/2 := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
  rw [alg]
  dsimp only [D]
  rw [derivative_in_frame P hf F v,derivative_in_frame P hf F (Complex.I • v),map_smul]

theorem scalarGradient_coeffs (P : BackgroundScale) {f : Resolved → ℂ} (hf : ScalarSmooth f)
    {y : Resolved} (F : SurfaceFrame y) :
    chartCoeffs F (scalarGradient P f y)=holPart (fderiv ℝ (chartValue F.index f) F.parameter.val) := by
  apply Prod.ext
  · change scalarGradient P f y (F.components.symm (1,0))=_
    rw [scalarGradient_apply P hf F,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · change scalarGradient P f y (F.components.symm (0,1))=_
    rw [scalarGradient_apply P hf F,ContinuousLinearEquiv.apply_symm_apply]
    rfl

theorem scalarGradient_smooth (P : BackgroundScale) {f : Resolved → ℂ} (hf : ScalarSmooth f) :
    SmoothInCharts (scalarGradient P f) := by
  intro i z hz
  have hg := (hf i).contDiffAt (i.domain_open.mem_nhds hz)
  have df := hg.fderiv_right (m:=(⊤ : ℕ∞)) (by simp)
  have v (w : C2) := df.clm_apply (contDiffAt_const (c:=w))
  have sm (j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun x =>
      (fderiv ℝ (chartValue i f) x (axis j)-Complex.I*fderiv ℝ (chartValue i f) x (Complex.I • axis j))/2) z :=
    ((v _).sub (contDiffAt_const.mul (v _))).div_const _
  apply ContDiffAt.contDiffWithinAt
  apply ((sm 0).prodMk (sm 1)).congr_of_eventuallyEq
  filter_upwards [i.domain_open.mem_nhds hz] with x hx
  rw [representative_at (scalarGradient P f) i ⟨x,hx⟩,scalarGradient_coeffs P hf (i.atParam ⟨x,hx⟩)]
  rfl

def smoothGradient (P : BackgroundScale) {f : Resolved → ℂ} (hf : ScalarSmooth f) : smoothFields :=
  ⟨scalarGradient P f,scalarGradient_smooth P hf⟩

theorem smoothGradient_hasPotential (P : BackgroundScale) {f : Resolved → ℂ} (hf : ScalarSmooth f) :
    HasPotential (smoothGradient P hf) f :=
  fun i => ⟨hf i,fun p => scalarGradient_coeffs P hf (i.atParam p)⟩

theorem potential_gradient_unique (P : BackgroundScale) {f : Resolved → ℂ} {u : smoothFields}
    (hu : HasPotential u f) : u=smoothGradient P (fun i => (hu i).1) := by
  apply Subtype.ext
  funext y
  ext v
  let F := P.frame y
  have e : chartCoeffs F (u.val y)=chartCoeffs F (scalarGradient P f y) := by
    rcases F with ⟨i,p,hp⟩
    subst y
    exact ((hu i).2 p).trans (scalarGradient_coeffs P (fun j => (hu j).1) (i.atParam p)).symm
  have s := congrArg (fun a => HodgeAffine.covPair a (F.components v)) e
  change (u.val y) v=(scalarGradient P f y) v
  simpa only [chart_eval,ContinuousLinearEquiv.symm_apply_apply] using s

theorem weakInverse_all_potentials (P : BackgroundScale) (θ : Density) (F : CotangentL2 P θ)
    {f : Resolved → ℂ} (hf : ScalarSmooth f) :
    inner ℝ (weakInverse P θ F) (((↑) : Fields P θ → CotangentL2 P θ) (smoothGradient P hf))=
      inner ℝ F (((↑) : Fields P θ → CotangentL2 P θ) (smoothGradient P hf)) :=
  weakInverse_test P θ F (smoothGradient_hasPotential P hf)

end Ricci5.Kummer.Variational
