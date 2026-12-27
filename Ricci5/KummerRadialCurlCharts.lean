import Ricci5.KummerPrescribedHodgeData

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Descent of the angular covector k(x)(z₁ dz₂ - z₂ dz₁). Its two
regular expressions in affine O(-2) coordinates are ±k(x) w dt.
The compact support permits extension by zero on the K3 exterior. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric FibreWeight HodgeAffine Wirtinger ChartCompactness Annular Concentration

theorem chart_regularity_transfer (u : OneForm) {y : Resolved} (F G : SurfaceFrame y)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) (representative u G.index) G.parameter.val) :
    ContDiffAt ℝ (⊤ : ℕ∞) (representative u F.index) F.parameter.val := by
  rcases F with ⟨i,p,rfl⟩
  rcases G with ⟨j,q,hq⟩
  letI : Nonempty i.domain := ⟨p⟩
  letI : Nonempty j.domain := ⟨q⟩
  let H := j.chart ∘ i.chart.symm
  have hx : p.val∈i.chart.target := i.chart_target.symm ▸ p.property
  have hs : i.chart.symm p.val∈j.chart.source := by rw [i.chart_symm_param p,←hq]; exact j.param_mem_source q
  have hp : H p.val=q.val := by simp only [H,comp_apply,i.chart_symm_param,←hq,j.chart_param]
  have dh := atlas_change_analytic i.mem_atlas j.mem_atlas hx hs
  change ContDiffAt ℝ (⊤ : ℕ∞) (representative u j) q.val at hg
  rw [←hp] at hg
  have v := hg.comp p.val (((dh.restrict_scalars ℝ).of_le le_top) :
    ContDiffAt ℝ (⊤ : ℕ∞) H p.val)
  let ev (a z : C2) := covPair (representative u j (H z)) (fderiv ℂ H z a)
  have sm (a : C2) : ContDiffAt ℝ (⊤ : ℕ∞) (ev a) p.val := by
    have t : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => fderiv ℂ H z a) p.val :=
      (((dh.fderiv_right (m:=⊤) (by simp)).clm_apply (contDiffAt_const (c:=a))).restrict_scalars ℝ).of_le le_top
    exact (v.fst.mul t.fst).add (v.snd.mul t.snd)
  apply ((sm (1,0)).prodMk (sm (0,1))).congr_of_eventuallyEq
  filter_upwards [i.domain_open.mem_nhds p.property,(i.chart.symm.continuousAt hx).preimage_mem_nhds
    (j.chart.open_source.mem_nhds hs)] with z hz hn
  let a : i.domain := ⟨z,hz⟩
  change i.chart.symm z∈j.chart.source at hn
  rw [i.chart_symm_param a] at hn
  obtain ⟨d,e⟩ := j.source_rep hn
  let F := i.atParam a
  let G : SurfaceFrame (i.param a) := ⟨j,d,e⟩
  have he : H z=d.val := by rw [show H z=j.chart (i.chart.symm a.val) from rfl,
    i.chart_symm_param a,←e,j.chart_param]
  have identity (v : C2) : ev v z=covPair (representative u i z) v := by
    have E := chart_change F G (u _) v
    rw [←representative_frame u G,←representative_frame u F] at E
    change covPair (representative u j (H z)) (fderiv ℂ H z v)=_
    rw [he]
    exact E
  apply Prod.ext
  · simpa [covPair] using (identity (1,0)).symm
  · simpa [covPair] using (identity (0,1)).symm

def angularSlope {S B : ℝ} (U : SupportedFlux S B) (x : ℝ) := U.val x/x^2

private theorem angular_smooth {S B : ℝ} (hS : 0<S) (U : SupportedFlux S B) :
    ContDiff ℝ (⊤ : ℕ∞) (angularSlope U) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x<S
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [angularSlope,U.core t ht.le]
  exact U.smooth.contDiffAt.div (contDiffAt_id.pow 2) (pow_ne_zero 2 (hS.trans_le (le_of_not_gt h)).ne')

def curlCoeffs {S B : ℝ} (U : SupportedFlux S B) : ChartIndex → C2 → C2
  | .window _,_ => 0
  | .cap _ s,q => (((if s then -1 else 1 : ℂ)*q.2)*(angularSlope U (radiusSq q):ℂ),0)

private theorem exterior_coeffs {S B : ℝ} (U : SupportedFlux S B) (hf : 2*B<(coreRadius/2)^2)
    (i : ChartIndex) (p : i.domain) (he : i.param p∈exterior B) : curlCoeffs U i p.val=0 := by
  cases i with
  | window t => rfl
  | cap b s => simp [curlCoeffs,angularSlope,U.exterior _ (exterior_cap_flat hf b s p he).le]

theorem exterior_coeffs_all {S B : ℝ} (U : SupportedFlux S B) (hf : 2*B<(coreRadius/2)^2)
    {y : Resolved} (F : SurfaceFrame y) (he : y∈exterior B) : curlCoeffs U F.index F.parameter.val=0 :=
  exterior_coeffs U hf F.index F.parameter (by rw [F.at_point]; exact he)

private theorem caps_pair {S B : ℝ} (hS : 0<S) (U : SupportedFlux S B) (b c : Tip) (s t : Bool)
    [Nonempty (ChartIndex.cap b s).domain] [Nonempty (ChartIndex.cap c t).domain]
    (p q : affineDomain) (he : chartParam b s p=chartParam c t q) (v : C2) :
    let i := ChartIndex.cap b s
    let j := ChartIndex.cap c t
    covPair (curlCoeffs U j q.val) (fderiv ℂ (j.chart ∘ i.chart.symm) p.val v)=
      covPair (curlCoeffs U i p.val) v := by
  let i := ChartIndex.cap b s
  let j := ChartIndex.cap c t
  have hx : p.val∈i.chart.target := i.chart_target.symm ▸ p.property
  have hj : i.chart.symm p.val∈j.chart.source := by
    rw [i.chart_symm_param p,show i.param p=j.param q from he]; exact j.param_mem_source q
  obtain ⟨hbc,_,ch⟩ := cap_chart_formula b c s t hx hj
  subst c
  have hv : capChange s t p.val=q.val := ch.self_of_nhds.symm.trans (by
    rw [comp_apply,i.chart_symm_param p,show i.param p=(ChartIndex.cap b t).param q from he,
      (ChartIndex.cap b t).chart_param q])
  have hr : radiusSq p.val=radiusSq q.val := by rw [←(cap_radius_data b s p).2,he,(cap_radius_data b t q).2]
  dsimp only
  rw [ch.fderiv_eq (𝕜:=ℂ)]
  by_cases h : s=t
  · subst t
    have iden : capChange s s=id := by funext z; simp [capChange]
    rw [iden] at hv ⊢
    rw [←hv]
    simp
  by_cases sm : radiusSq p.val≤S
  · simp [curlCoeffs,covPair,angularSlope,←hr,U.core _ sm]
  have achange : capChange s t=affineChange := by funext z; simp [capChange,h]
  have nz : p.val.1≠0 := by
    intro ez
    have qz : q.val.2=0 := by rw [←hv,achange]; simp [affineChange,ez]
    apply sm
    rw [hr,radiusSq,qz,norm_zero,zero_mul]
    exact hS.le
  rw [achange] at hv ⊢
  simp only [curlCoeffs,covPair,zero_mul,add_zero,←hr,change_derivative nz]
  have k : q.val.2=p.val.1^2*p.val.2 := by rw [←hv]; rfl
  rw [k]
  cases s <;> cases t <;> simp_all only [Bool.false_eq_true,if_false,if_true,not_true_eq_false,not_false_eq_true]
  all_goals field_simp [nz]

private def largeScale (P : BackgroundScale) {B : ℝ} (hSB : P.S≤B) (hf : 2*B<(coreRadius/2)^2) : BackgroundScale :=
  { P with S := B, hS := P.hS.trans_le hSB, fit := hf, small := P.small.trans_le (by gcongr; exact P.hS.le) }

def angularCorrection (P : BackgroundScale) {B : ℝ} (hSB : P.S≤B) (hf : 2*B<(coreRadius/2)^2)
    (U : SupportedFlux P.S B) (y : Resolved) : SurfaceTangent y →L[ℂ] ℂ :=
  let F := (largeScale P hSB hf).frame y
  (covMap (curlCoeffs U F.index F.parameter.val)).comp F.components.toContinuousLinearMap

theorem angular_eval (P : BackgroundScale) {B : ℝ} (hSB : P.S≤B) (hf : 2*B<(coreRadius/2)^2)
    (U : SupportedFlux P.S B) {y : Resolved} (F : SurfaceFrame y) (hF : y∈F.index.active B) (v : SurfaceTangent y) :
    angularCorrection P hSB hf U y v=covPair (curlCoeffs U F.index F.parameter.val) (F.components v) := by
  let G := (largeScale P hSB hf).frame y
  have hG : y∈G.index.active B := (largeScale P hSB hf).frame_active y
  change covPair (curlCoeffs U G.index G.parameter.val) (G.components v)=_
  by_cases he : y∈exterior B
  · rw [exterior_coeffs U hf G.index G.parameter (by rw [G.at_point]; exact he),exterior_coeffs U hf F.index F.parameter (by rw [F.at_point]; exact he)]
    simp [covPair]
  rcases F with ⟨i,p,rfl⟩
  rcases E : G with ⟨j,q,eqn⟩
  rw [E] at hG
  cases i with
  | window => exact False.elim (he hF)
  | cap b s =>
    cases j with
    | window => exact False.elim (he hG)
    | cap c t =>
      let F := (ChartIndex.cap b s).atParam p
      let H : SurfaceFrame ((ChartIndex.cap b s).param p) := ⟨.cap c t,q,eqn⟩
      change covPair (curlCoeffs U (.cap c t) q.val) (H.components v)=
        covPair (curlCoeffs U (.cap b s) p.val) (F.components v)
      rw [F.components_change H]
      exact @caps_pair _ P.S B P.hS U b c s t ⟨p⟩ ⟨q⟩ p q eqn.symm _

theorem angular_representative (P : BackgroundScale) {B : ℝ} (hSB : P.S≤B) (hf : 2*B<(coreRadius/2)^2)
    (U : SupportedFlux P.S B) (i : ChartIndex) (q : i.domain) (ha : i.param q∈i.active B) :
    representative (angularCorrection P hSB hf U) i q.val=curlCoeffs U i q.val := by
  rw [representative_at]
  let F := i.atParam q
  apply Prod.ext
  · change angularCorrection P hSB hf U _ (F.components.symm (1,0))=_
    rw [angular_eval P hSB hf U F ha,F.components.apply_symm_apply]; simp [F,ChartIndex.atParam,covPair]
  · change angularCorrection P hSB hf U _ (F.components.symm (0,1))=_
    rw [angular_eval P hSB hf U F ha,F.components.apply_symm_apply]; simp [F,ChartIndex.atParam,covPair]

private theorem coeff_smooth (P : BackgroundScale) {B : ℝ} (U : SupportedFlux P.S B)
    (i : ChartIndex) (q : C2) : ContDiffAt ℝ (⊤ : ℕ∞) (curlCoeffs U i) q := by
  cases i with
  | window => exact contDiffAt_const
  | cap b s =>
    by_cases sm : radiusSq q<P.S
    · apply (contDiffAt_const (c:=(0:C2))).congr_of_eventuallyEq
      filter_upwards [radiusSq_continuous.continuousAt.eventually_lt continuousAt_const sm] with a ha
      simp [curlCoeffs,angularSlope,U.core _ ha.le]
    have nz : q.2≠0 := by intro e; apply sm; simpa [radiusSq,e] using P.hS
    have h := Complex.ofRealCLM.contDiff.contDiffAt.comp q
      ((angular_smooth P.hS U).contDiffAt.comp _ (radiusSq_smoothAt nz))
    exact ((contDiffAt_const.mul contDiffAt_snd).mul h).prodMk contDiffAt_const

theorem angular_section_smooth (P : BackgroundScale) {B : ℝ} (hSB : P.S≤B) (hf : 2*B<(coreRadius/2)^2)
    (U : SupportedFlux P.S B) : SmoothInCharts (angularCorrection P hSB hf U) := by
  intro i z hz
  let q : i.domain := ⟨z,hz⟩
  let F := i.atParam q
  let Q := largeScale P hSB hf
  let G := Q.frame (i.param q)
  apply ContDiffAt.contDiffWithinAt
  apply chart_regularity_transfer _ F G
  have active := Q.frame_active (i.param q)
  change i.param q∈G.index.active B at active
  have hmem : G.parameter.val∈G.chart.target := G.value ▸ G.chart.map_source G.in_source
  have sy : G.chart.symm G.parameter.val=i.param q := by rw [←G.value,G.chart.left_inv G.in_source]
  have ha : G.chart.symm G.parameter.val∈G.index.active B := by rwa [sy]
  have germ : representative (angularCorrection P hSB hf U) G.index =ᶠ[𝓝 G.parameter.val] curlCoeffs U G.index := by
    filter_upwards [G.index.domain_open.mem_nhds G.parameter.property,
      (G.chart.symm.continuousAt hmem).preimage_mem_nhds ((G.index.active_open B).mem_nhds ha)] with w hw hactive
    let a : G.index.domain := ⟨w,hw⟩
    have e : G.chart.symm w=G.index.param a := @ChartIndex.chart_symm_param _ G.index ⟨G.parameter⟩ a
    exact angular_representative P hSB hf U G.index a (e ▸ hactive)
  exact (coeff_smooth P U G.index G.parameter.val).congr_of_eventuallyEq germ

end Ricci5.Kummer.RadialHodge
