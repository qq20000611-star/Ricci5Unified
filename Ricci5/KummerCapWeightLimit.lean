import Ricci5.KummerCoreArithmetic
import Ricci5.KummerWeightScaling

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A global field in the degenerating family supplies both chart
compatibility and the decay of any smooth limit on the complete cap. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric HodgeAffine

theorem representative_frame (u : OneForm) {y : Resolved} (F : SurfaceFrame y) :
    representative u F.index F.parameter.val=chartCoeffs F (u y) := by
  rcases F with ⟨i,p,rfl⟩
  exact representative_at u i p

private theorem in_both (b : Tip) (f : affineDomain) (hs : f.val.1≠0) :
    chartParam b true f∈chartSet b false := by
  have hi:=param_mem b true f
  refine ⟨hi.1,hi.2.1,?_⟩
  change 0<1+orient false (if b=b then orient true (Hopf.fromSlope f.val.1) else 0) 0
  rw [if_pos rfl]
  change 0<1+ -((1-Complex.normSq f.val.1)/(1+Complex.normSq f.val.1))
  have hpos:=Complex.normSq_pos.mpr hs
  have hh : (1-Complex.normSq f.val.1)/(1+Complex.normSq f.val.1)<1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  linarith

theorem cap_representative_change (u : OneForm) (b : Tip) (f : affineDomain) (hp : f.val.1≠0) :
    representative u (.cap b true) f.val=HodgeOverlap.pull (representative u (.cap b false)) f.val := by
  let y:=chartParam b true f
  have hn : y∈chartSet b false := in_both b f hp
  let g:=affineChart b false ⟨y,hn⟩
  have hg : chartParam b false g=y := congrArg Subtype.val ((affineChart b false).left_inv ⟨y,hn⟩)
  let i:=ChartIndex.cap b true
  let j:=ChartIndex.cap b false
  let F : SurfaceFrame y:=i.atParam f
  let G : SurfaceFrame y:=⟨j,g,hg⟩
  letI : Nonempty i.domain:=⟨f⟩
  letI : Nonempty j.domain:=⟨g⟩
  have hx : f.val∈i.chart.target := i.chart_target.symm ▸ f.property
  have hy : i.chart.symm f.val∈j.chart.source := by
    rw [i.chart_symm_param f]
    exact G.in_source
  have e := (cap_chart_formula b b true false hx hy).2.2.fderiv_eq (𝕜:=ℂ)
  have ev : g.val=affineChange f.val := by
    have H := (cap_coordinates_change b true false y (param_mem b true f) hn).1
    change coordinates b false y=affineChange (coordinates b true (chartParam b true f)) at H
    rw [coordinates_param] at H
    exact H
  have deriv : fderiv ℂ (G.chart ∘ F.chart.symm) f.val=(HodgeOverlap.transition f.val).tangent := by
    rw [HodgeOverlap.tangent_eq hp]
    exact e
  have left := representative_frame u F
  have right := representative_frame u G
  change representative u (.cap b true) f.val=_ at left
  change representative u (.cap b false) g.val=_ at right
  rw [left,HodgeOverlap.pull,←ev,right]
  have H (v : C2) : covPair (chartCoeffs F (u y)) v=
      covPair ((HodgeOverlap.transition f.val).dual (chartCoeffs G (u y))) v := by
    rw [Frame.pair,←deriv]
    exact (chart_change F G (u y) v).symm
  exact Prod.ext (by simpa [covPair] using H (1,0)) (by simpa [covPair] using H (0,1))

private theorem scale_change (a : ℝ) (p : C2) :
    affineChange (CapHodgeScale.linear a p)=CapHodgeScale.linear a (affineChange p) := by
  apply Prod.ext <;> simp [affineChange,CapHodgeScale.linear_apply,CapScale.dilate,Complex.real_smul]; ring

private theorem dual_change (a : ℝ) (p w : C2) :
    CapHodgeScale.linear a ((HodgeOverlap.transition (CapHodgeScale.linear a p)).dual w)=
      (HodgeOverlap.transition p).dual (CapHodgeScale.linear a w) := by
  apply Prod.ext <;> simp [HodgeOverlap.transition,Frame.dual_apply,CapHodgeScale.linear_apply,CapScale.dilate,Complex.real_smul] <;> ring

theorem cap_normal_change (a δ : ℝ) (u : OneForm) (b : Tip) {p : C2} (hp : p.1≠0)
    (hi : CapHodgeScale.linear a p∈affineDomain) :
    capNormal a δ u b true p=HodgeOverlap.pull (capNormal a δ u b false) p := by
  let f : affineDomain := ⟨CapHodgeScale.linear a p,hi⟩
  have h:=cap_representative_change u b f hp
  change representative u (.cap b true) (CapHodgeScale.linear a p)=
    (HodgeOverlap.transition (CapHodgeScale.linear a p)).dual
      (representative u (.cap b false) (affineChange (CapHodgeScale.linear a p))) at h
  change multiplier a δ • CapHodgeScale.linear a (representative u (.cap b true) (CapHodgeScale.linear a p))=
    (HodgeOverlap.transition p).dual (multiplier a δ • CapHodgeScale.linear a
      (representative u (.cap b false) (CapHodgeScale.linear a (affineChange p))))
  rw [h,dual_change,scale_change]
  exact (((HodgeOverlap.transition p).dual.restrictScalars ℝ).map_smul _ _).symm

theorem cap_eventually_in_domain {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (p : C2) :
    ∀ᶠ n in atTop, CapHodgeScale.linear (a n) p∈affineDomain := by
  have small : Tendsto (fun n => (a n)^2*radiusSq p) atTop (𝓝 0) := by
    simpa using (ha.pow 2).mul_const (radiusSq p)
  filter_upwards [small.eventually_lt_const core_sq_pos] with n hn
  change radiusSq (CapScale.dilate (a n) p)<_
  rwa [CapScale.dilate_radius]

theorem cap_limit_agrees {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) {δ : ℝ}
    {u : ℕ → OneForm} {b : ℕ → Tip} {w : Bool → C2 → C2}
    (hv : ∀ i p, Tendsto (fun n => capNormal (a n) δ (u n) (b n) i p) atTop (𝓝 (w i p))) :
    HodgeOverlap.Agree w := by
  intro p hp
  have lim:=((HodgeOverlap.transition p).dual.continuous.continuousAt.tendsto).comp (hv false (affineChange p))
  apply tendsto_nhds_unique (hv true p) (lim.congr' ?_)
  filter_upwards [cap_eventually_in_domain ha p] with n hn
  exact (cap_normal_change _ _ _ _ hp hn).symm

theorem cap_limit_weight {P : ℕ → BackgroundScale} (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0)) {δ M : ℝ}
    {u : ℕ → OneForm} (hb : ∀ n, Bounded (P n) δ M (u n)) {b : ℕ → Tip} {w : Bool → C2 → C2}
    (hv : ∀ i p, Tendsto (fun n => capNormal (P n).a δ (u n) (b n) i p) atTop (𝓝 (w i p))) :
    ∀ i p, HodgeOverlap.affineDualSquare 1 p (w i p)≤M*(1+fibreSquare p)^(δ/2) := by
  apply fun i p => HodgeOverlap.weight_passes_to_limit hv (R:=0) ?_ i p (fibreSquare_nonneg _)
  intro i p _
  have small : Tendsto (fun n => ((P n).a^2/(P n).S)*radiusSq p) atTop (𝓝 0) := by
    simpa using hS.mul_const (radiusSq p)
  filter_upwards [cap_eventually_in_domain ha p,small.eventually_lt_const one_pos] with n hi hs
  let f : affineDomain := ⟨_,hi⟩
  have e : (P n).a^2*radiusSq p<(P n).S := by
    rw [div_mul_eq_mul_div] at hs
    simpa using (div_lt_iff₀ (P n).hS).mp hs
  have eqn:=cap_mass (P n) δ (u n) (b n) i p f rfl e
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (fibreSquare_nonneg _)) _)).mp
    (eqn.le.trans (hb n _))

/-- For limits of genuine covectors, neither transition compatibility nor a
separate decay bound on the noncompact model is an input. -/
theorem cap_limit_zero {P : ℕ → BackgroundScale} (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0)) {δ M : ℝ} (hδ : δ<0)
    {u : ℕ → OneForm} (hb : ∀ n, Bounded (P n) δ M (u n)) {b : ℕ → Tip} {w : Bool → C2 → C2}
    (hv : ∀ i p, Tendsto (fun n => capNormal (P n).a δ (u n) (b n) i p) atTop (𝓝 (w i p)))
    (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (w i))
    (hr : ∀ i p, HodgeOverlap.residual 1 one_pos (w i) p=0) : ∀ i p, w i p=0 :=
  HodgeOverlap.smooth_weighted_zero one_pos hδ hs (cap_limit_agrees ha hv) hr
    ⟨M,0,fun i p _ => cap_limit_weight ha hS hb hv i p⟩

theorem family_cap_scales {P : ℕ → BackgroundScale} {R : ℕ → ℝ} (hR : Tendsto R atTop (𝓝 0))
    (ha : ∀ n,(P n).a=R n^8) (hS : ∀ n,(P n).S=R n^2) :
    Tendsto (fun n => (P n).a) atTop (𝓝 0) ∧ Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0) := by
  constructor
  · simpa only [ha,zero_pow (by decide : 8≠0)] using hR.pow 8
  · have eqn (n) : (P n).a^2/(P n).S=R n^14 := by
      have hn : R n≠0 := by intro hz; simpa [hS,hz] using (P n).hS
      rw [ha,hS]; field_simp
    simpa only [eqn,zero_pow (by decide : 14≠0)] using hR.pow 14

end Ricci5.Kummer.FibreWeight
