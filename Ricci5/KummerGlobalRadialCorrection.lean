import Ricci5.KummerRadialPotential

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The local solution is the pullback of one smooth complex-linear
covector field on the compact Kummer resolution. All cap labels use the
same potential. The Hodge identities are for the actual physical rows. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric FibreWeight HodgeAffine Wirtinger ChartCompactness Annular Concentration

private def realDifferential (P : BackgroundScale) (B : ℝ) (U : SupportedFlux P.S B) (y : Resolved) :
    SurfaceTangent y →L[ℝ] ℝ :=
  let F := P.frame y
  (fderiv ℝ (inCoordinates F (potential P B U)) F.parameter.val).comp
    (F.components.toContinuousLinearMap.restrictScalars ℝ)

def correction (P : BackgroundScale) (B : ℝ) (U : SupportedFlux P.S B) : OneForm :=
  (1/2:ℝ) • ofRealForm (realDifferential P B U)

private theorem real_in_frame (P : BackgroundScale) {B : ℝ} (U : SupportedFlux P.S B)
    (hfit : 2*B<(coreRadius/2)^2) {y : Resolved} (F : SurfaceFrame y) (v : SurfaceTangent y) :
    realDifferential P B U y v=fderiv ℝ (inCoordinates F (potential P B U)) F.parameter.val (F.components v) := by
  let G := P.frame y
  have hg := (smooth_in_frame P U hfit G).differentiableAt (by simp)
  have hd := (chart_change_hol F G).differentiableAt (by simp)
  rw [←transition_value F G] at hg
  have he := (change_coordinates F G (potential P B U)).fderiv_eq (𝕜:=ℝ)
  rw [he, (hg.hasFDerivAt.comp _ (hd.hasFDerivAt.restrictScalars ℝ)).fderiv,
    ContinuousLinearMap.comp_apply,transition_value F G]
  change _=fderiv ℝ (inCoordinates G (potential P B U)) G.parameter.val
    ((fderiv ℂ (G.chart ∘ F.chart.symm) F.parameter.val) (F.components v))
  rw [← F.components_change G]
  rfl

def holPart (D : C2 →L[ℝ] ℝ) (v : C2) : ℂ := (1/2:ℂ)*((D v:ℂ)-Complex.I*(D (Complex.I • v):ℂ))

theorem correction_eval (P : BackgroundScale) {B : ℝ} (U : SupportedFlux P.S B)
    (hfit : 2*B<(coreRadius/2)^2) {y : Resolved} (F : SurfaceFrame y) (v : SurfaceTangent y) :
    correction P B U y v = holPart (fderiv ℝ (inCoordinates F (potential P B U)) F.parameter.val) (F.components v) := by
  change ((1/2:ℝ):ℂ)*((realDifferential P B U y v:ℂ)-Complex.I*(realDifferential P B U y (Complex.I • v):ℂ))=_
  rw [real_in_frame P U hfit F, real_in_frame P U hfit F, map_smul]
  push_cast
  rfl

private theorem part_smooth {g : C2 → ℝ} {p : C2} (hg : ContDiffAt ℝ (⊤ : ℕ∞) g p) (v : C2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => holPart (fderiv ℝ g z) v) p := by
  have hd := hg.fderiv_right (m:=(⊤ : ℕ∞)) (by simp)
  have ev (w : C2) := Complex.ofRealCLM.contDiff.contDiffAt.comp p (hd.clm_apply (contDiffAt_const (c:=w)))
  exact contDiffAt_const.mul ((ev v).sub (contDiffAt_const.mul (ev _)))

theorem correction_smooth (P : BackgroundScale) {B : ℝ} (U : SupportedFlux P.S B) (hfit : 2*B<(coreRadius/2)^2) :
    SmoothInCharts (correction P B U) := by
  intro i z hz
  let q : i.domain := ⟨z,hz⟩
  letI : Nonempty i.domain := ⟨q⟩
  let g := potential P B U ∘ i.chart.symm
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) g z := smooth_in_frame P U hfit (i.atParam q)
  apply ContDiffAt.contDiffWithinAt
  apply ((part_smooth hg (1,0)).prodMk (part_smooth hg (0,1))).congr_of_eventuallyEq
  filter_upwards [i.domain_open.mem_nhds hz] with w hw
  let u : i.domain := ⟨w,hw⟩
  let F := i.atParam u
  rw [representative_at (correction P B U) i u]
  apply Prod.ext
  · change correction P B U _ (F.components.symm (1,0))=_
    rw [correction_eval P U hfit F, F.components.apply_symm_apply]
    rfl
  · change correction P B U _ (F.components.symm (0,1))=_
    rw [correction_eval P U hfit F, F.components.apply_symm_apply]
    rfl

theorem correction_exterior (P : BackgroundScale) {B : ℝ} (U : SupportedFlux P.S B) (hfit : 2*B<(coreRadius/2)^2)
    {y : Resolved} (he : y∈exterior B) : correction P B U y=0 := by
  apply ContinuousLinearMap.ext
  intro v
  let F := P.frame y
  rw [correction_eval P U hfit F, (potential_exterior_germ P U F he).fderiv_eq (𝕜:=ℝ)]
  simp [holPart]

theorem correction_core (P : BackgroundScale) {B : ℝ} (U : SupportedFlux P.S B) (hfit : 2*B<(coreRadius/2)^2)
    (b : Tip) (s : Bool) (q : affineDomain) (hq : radiusSq q.val<P.S) :
    correction P B U (chartParam b s q)=0 := by
  let F := (ChartIndex.cap b s).atParam q
  have z : inCoordinates F (potential P B U) =ᶠ[𝓝 q.val] (fun _ => radialPotential P.a P.S B U P.S) := by
    filter_upwards [in_cap_germ P U hfit F (b:=b) (s:=s) rfl,
      radiusSq_continuous.continuousAt.eventually_lt continuousAt_const hq] with t ht hs
    exact ht.trans (potential_core P.hS U hs.le)
  apply ContinuousLinearMap.ext
  intro v
  calc
    _ = _ := correction_eval P U hfit F v
    _ = _ := by
      change holPart (fderiv ℝ (inCoordinates F (potential P B U)) q.val) _=_
      rw [z.fderiv_eq]
      simp [holPart]

private theorem hol_axis {g : C2 → ℝ} {p : C2} (hg : DifferentiableAt ℝ g p) (i : Fin 2) :
    holPart (fderiv ℝ g p) (axis i)= star (bar i (fun z => (g z:ℂ)) p) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp p hg.hasFDerivAt
  unfold bar
  rw [show fderiv ℝ (fun z => (g z:ℂ)) p=_ from h.fderiv]
  simp [holPart,star_mul',sub_eq_add_neg]

theorem correction_in_lift (P : BackgroundScale) {B : ℝ} (U : SupportedFlux P.S B) (hfit : 2*B<(coreRadius/2)^2)
    (b : Tip) (s : Bool) {p : C2} (hl : lead s p≠0) (hb : flatNorm p<coreRadius^2) :
    inLift (correction P B U) b s p=solution P.a P.S U.val p := by
  let q : affineDomain := ⟨encodeFlat s p, by change radiusSq _<_; rwa [(encode_pullbacks s hl).1]⟩
  let F := (ChartIndex.cap b s).atParam q
  let g := inCoordinates F (potential P B U)
  let Φ := radialPotential P.a P.S B U
  have hs := (smooth_in_frame P U hfit F).differentiableAt (by simp)
  have hd := (encode_analytic s hl).differentiableAt (by simp)
  have eqc : g ∘ encodeFlat s =ᶠ[𝓝 p] Φ ∘ flatNorm := by
    have lifted := (in_cap_germ P U hfit F (b:=b) (s:=s) rfl).comp_tendsto
      hd.continuousAt.tendsto
    have cont : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
    filter_upwards [lifted,cont.continuousAt.eventually_ne hl] with z hz hn
    exact hz.trans (congrArg Φ (encode_pullbacks s hn).1)
  have d : fderiv ℝ (Φ ∘ flatNorm) p=(fderiv ℝ g (encodeFlat s p)).comp
      ((fderiv ℂ (encodeFlat s) p).restrictScalars ℝ) :=
    eqc.symm.fderiv_eq.trans ((hs.hasFDerivAt.comp p (hd.hasFDerivAt.restrictScalars ℝ)).fderiv)
  have eval (i : Fin 2) :
      covPair (inLift (correction P B U) b s p) (axis i)=
        (slope P.a P.S U.val (flatNorm p):ℂ)*star (component p i) := by
    rw [lift_eval (correction P B U) b s (f:=q) rfl]
    change correction P B U ((ChartIndex.cap b s).param q) (F.components.symm ((fderiv ℂ (encodeFlat s) p) (axis i)))=_
    rw [correction_eval P U hfit F, F.components.apply_symm_apply]
    have hp := potential_deriv (a:=P.a) P.hS U (flatNorm p)
    change holPart (fderiv ℝ g (encodeFlat s p)) ((fderiv ℂ (encodeFlat s) p) (axis i))=_
    rw [show holPart (fderiv ℝ g (encodeFlat s p)) ((fderiv ℂ (encodeFlat s) p) (axis i))=
        holPart (fderiv ℝ (Φ ∘ flatNorm) p) (axis i) from by simp [d,holPart]]
    rw [hol_axis (hp.differentiableAt.comp p (flatNorm_smooth.differentiable (by simp) p))]
    change star (bar i (fun z => (Φ (flatNorm z):ℂ)) p)=_
    rw [bar_radial (g:=Φ) hp]
    simp [star_mul']
  apply Prod.ext
  · simpa [covPair,axis,component,solution,field] using eval 0
  · simpa [covPair,axis,component,solution,field] using eval 1

/-- The same global section solves the physical gauge equation on every
punctured cap, including both coordinate descriptions of their overlaps. -/
theorem physical_correction (P : BackgroundScale) {B : ℝ} (U : SupportedFlux P.S B) (hfit : 2*B<(coreRadius/2)^2)
    (b : Tip) (s : Bool) {p : C2} (hl : lead s p≠0) (hpos : 0<flatNorm p) (hb : flatNorm p<coreRadius^2) :
    hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ (inLift (correction P B U) b s) p)=
      (0,((deriv U.val (flatNorm p)/(2*flatNorm p*Radial.density P.a P.S (flatNorm p)):ℝ):ℂ)) := by
  have cont : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
  have eqc : inLift (correction P B U) b s =ᶠ[𝓝 p] solution P.a P.S U.val := by
    filter_upwards [cont.continuousAt.eventually_ne hl,flatNorm_smooth.continuous.continuousAt.eventually_lt
      continuousAt_const hb] with z hz h
    exact correction_in_lift P U hfit b s hz h
  rw [eqc.fderiv_eq (𝕜:=ℝ)]
  exact physical_rows P.hS hpos (Radial.density_positive P.hS cutoffDerivativeBound_spec.1
    cutoffDerivativeBound_spec.2 P.small hpos).ne' ((U.smooth.differentiable (by simp) _).hasDerivAt)

end Ricci5.Kummer.RadialHodge
