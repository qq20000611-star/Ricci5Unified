import Ricci5.KummerC2MongeLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The Monge–Ampère equation for a twice differentiable potential is the
same equation in every active chart. In the holomorphic atlas its numerator
is constant on each chart, including across the exceptional curves. -/
noncomputable section
open Set Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric RealGeometry RadialHodge MetricRigidity

theorem dc_germ_pull_two {T : C2 → C2} {p : C2} {f g : C2 → ℝ}
    (hT : ContDiffAt ℂ ⊤ T p) (hg : ContDiffAt ℝ 2 g (T p))
    (he : f =ᶠ[𝓝 p] g ∘ T) : dc f =ᶠ[𝓝 p] pullOne T (dc g) := by
  have Ta := (hT.of_le (show (1:WithTop ℕ∞)≤⊤ from le_top)).eventually (by decide)
  have ga := (hg.of_le (show (1:WithTop ℕ∞)≤2 by norm_num)).eventually (by decide)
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


theorem exactKahler_change_two {f : Resolved → ℝ} {y : Resolved} (F G : SurfaceFrame y)
    (hg : ContDiffAt ℝ 2 (inCoordinates G f) G.parameter.val) (u v : C2) :
    exactKahlerChart F f ![u,v] = exactKahlerChart G f
      ![fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val u,
        fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val v] := by
  let T := G.chart ∘ F.chart.symm
  let p := F.parameter.val
  let g := inCoordinates G f
  have hT := chart_change_hol F G
  have va : T p=G.parameter.val := transition_value F G
  have h : ContDiffAt ℝ 2 g (T p) := va.symm ▸ hg
  have germ := dc_germ_pull_two hT h (change_coordinates F G f)
  have ge : asOne (dc (inCoordinates F f)) =ᶠ[𝓝 p] asOne (pullOne T (dc g)) :=
    germ.mono (fun x hx => congrArg (fun H : C2 →L[ℝ] ℝ =>
    ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=C2) (F:=ℝ) (0:Fin 1) H) hx)
  have e := ge.extDeriv_eq
  change dOne (dc (inCoordinates F f)) p=dOne (pullOne T (dc g)) p at e
  have tr : ContDiffAt ℝ (⊤:ℕ∞) T p := (hT.restrict_scalars ℝ).of_le le_top
  have dd : ContDiffAt ℝ 1 (dc g) (T p) := ((-(1/4:ℝ)) • (ContinuousLinearMap.compL ℝ C2 C2 ℝ).flip
    (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)).contDiff.contDiffAt.comp _ (h.fderiv_right (by norm_num))
  have d := dd.differentiableAt (by norm_num)
  have pd : DifferentiableAt ℝ (pullOne T (dc g)) p := (d.comp p (tr.differentiableAt (by simp))).clm_comp
    ((tr.fderiv_right (m:=1) (by exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).differentiableAt (by norm_num))
  change dOne (dc (inCoordinates F f)) p ![u,v]=dOne (dc g) G.parameter.val ![fderiv ℝ T p u,fderiv ℝ T p v]
  rw [e,←va,dOne_apply pd,dOne_apply d,pullOne_derivative tr d,pullOne_derivative tr d,
    (tr.isSymmSndFDerivAt (by simp <;> exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).eq u v]
  abel

theorem ddc_hermitian_two {f : C2 → ℝ} {p : C2} (hf : ContDiffAt ℝ 2 f p) :
    HermitianEntries (dOne (dc f) p) := by
  let D := fderiv ℝ (fderiv ℝ f) p
  have sy (u v : C2) : D u v=D v u :=
    (hf.isSymmSndFDerivAt (by norm_num)).eq u v
  have ja : Complex.I • oriented 0=oriented 1 := by simp [oriented,Prod.smul_mk]
  have jb : Complex.I • oriented 2=oriented 3 := by simp [oriented,Prod.smul_mk]
  have jc : Complex.I • oriented 1= -oriented 0 := by rw [←ja,smul_smul,Complex.I_mul_I,neg_one_smul]
  have jd : Complex.I • oriented 3= -oriented 2 := by rw [←jb,smul_smul,Complex.I_mul_I,neg_one_smul]
  constructor
  · simp only [upperEntry,ddc_at_two hf,ja,jb,jc,jd,map_neg]
    change (-D (oriented 3) (oriented 0)- -D (oriented 1) (oriented 2))/4=
      (D (oriented 2) (oriented 1)-D (oriented 0) (oriented 3))/4
    rw [sy (oriented 3),sy (oriented 1)]
    ring
  · simp only [upperEntry,ddc_at_two hf,ja,jb,jc,jd,map_neg]
    change (-D (oriented 2) (oriented 0)-D (oriented 1) (oriented 3))/4=_
    rw [sy (oriented 2),sy (oriented 1)]
    ring

private theorem pf_change_two {A B : Two} {T : C2 →L[ℝ] C2}
    (h : ∀ u v : C2, A ![u,v]=B ![T u,T v]) :
    formPf A=T.toLinearMap.det*formPf B := by
  have e : formPf A=pf (fun a b => B ![a,b]) (T ∘ oriented) := by
    simp only [formPf,pf,h,comp_apply]
  exact e.trans (pf_under_map B T oriented)

theorem mongeDensity_in_frame_two (P : BackgroundScale) {f : Resolved → ℝ}
    (t : ℝ) {y : Resolved} (G : SurfaceFrame y)
    (hf : ContDiffAt ℝ 2 (inCoordinates G f) G.parameter.val) (hg : y∈G.index.active P.S) :
    mongeDensity P f t y=densityInFrame P G f t := by
  let F := P.frame y
  let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  have base (u v : C2) : baseForm P F ![u,v]=baseForm P G ![T u,T v] :=
    baseForm_change P F G (P.frame_active _) hg _ _
  have trans (u v : C2) : (t • baseForm P F+exactKahlerChart F f) ![u,v]=
      (t • baseForm P G+exactKahlerChart G f) ![T u,T v] := by
    simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
      base,exactKahler_change_two F G hf]
    rfl
  have nonzero {y : Resolved} (J : SurfaceFrame y) : formPf (baseForm P J)≠0 := by
    rw [baseForm_pf]; exact (Wirtinger.chart_hessian_det_pos P J.index J.parameter).ne'
  apply (div_eq_div_iff (nonzero F) (nonzero G)).mpr
  rw [pf_change_two trans,pf_change_two base]; ring

private theorem pf_smoothAt {H : C2 → Two} {p : C2} (h : ContDiffAt ℝ (⊤ : ℕ∞) H p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => formPf (H z)) p := by
  have e (i j : Fin 4) : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => H z ![oriented i,oriented j]) p :=
    (ContinuousAlternatingMap.apply ℝ C2 ℝ ![oriented i,oriented j]).contDiff.contDiffAt.comp _ h
  exact (((e 0 1).mul (e 2 3)).sub ((e 0 2).mul (e 1 3))).add ((e 0 3).mul (e 1 2))

theorem active_chart_determinant {P : BackgroundScale} {f : Resolved → ℝ} {m : ℝ} {y : Resolved}
    (F : SurfaceFrame y) (hf : ContDiffAt ℝ 2 (inCoordinates F f) F.parameter.val) (ha : y∈F.index.active P.S)
    (eqn : mongeDensity P f 1 y=m*(P.relativeDensity y)⁻¹) :
    (hermitianCoefficients (potentialForm P F f)).determinant=m*Complex.normSq F.index.areaCoefficient := by
  have herm : HermitianEntries (potentialForm P F f) :=
    (ddc_hermitian (P.potential_smooth F.index).contDiffAt).add (ddc_hermitian_two hf)
  have b := P.determinant_relative_to_area F.index F.parameter (F.at_point.symm ▸ ha)
  rw [F.at_point] at b
  have pos := P.relativeDensity_positive y
  have base : 0<formPf (baseForm P F) := by rw [baseForm_pf]; exact Wirtinger.chart_hessian_det_pos P _ _
  rw [mongeDensity_in_frame_two P 1 F hf ha,densityInFrame,one_smul,div_eq_iff base.ne'] at eqn
  rw [← formPf_hermitian herm]
  change formPf (baseForm P F+exactKahlerChart F f)=_
  rw [eqn,baseForm_pf,b]
  field_simp [pos.ne']

end Ricci5.Kummer.Forms
