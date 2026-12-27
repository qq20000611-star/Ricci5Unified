import Ricci5.KummerCoreArithmetic
import Ricci5.KummerWeightedPatches

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A common normalized cube size, with two-sided comparisons for all
sections on all cubes of an actual cover of each degenerating Kummer K3. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric Schauder Annular

private theorem core_patches (L δ : ℝ) {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ B d C K : ℝ, 0<B ∧ 0<d ∧ 0<C ∧ 0<K ∧ ∀ (P : BackgroundScale) (b : Tip) (y : Resolved)
      {d' K' : ℝ}, d'≤d → K≤K' → radius b (blowdown y)<gateRadius →
      denominator b (blowdown y)<coreRadius^2 → denominator b (blowdown y)≤P.a^2*L →
      P.a^2*B<min P.S (coreRadius^2) → CorePatch P δ α d' C K' y := by
  obtain ⟨d,C,B,hd,hC,hB,old⟩:=CenteredCap.kummer_core_interior L hα hα'
  obtain ⟨l,u,hl,hu,cmp⟩:=core_comparison L δ
  have cont:=radiusSq_continuous.comp CenteredCap.location_smooth.continuous
  obtain ⟨V,hV⟩:=((isCompact_closedBall (0:C2) (max 1 L)).prod (isCompact_closedBall (0:E) 1)).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨max B V,min d 1,C,max l⁻¹ u,lt_max_of_lt_left hB,lt_min hd one_pos,hC,lt_max_of_lt_right hu,?_⟩
  intro P b y d' K' hfit hK hr hden hlevel hsmall
  have small:= (mul_le_mul_of_nonneg_left (le_max_left B V) (sq_nonneg P.a)).trans_lt hsmall
  obtain ⟨s,p,hy,hp,hp₁,hL,est,cubes⟩:=old P b y hr hden hlevel small
  have hweight : 1≤CapMetric.weight p.1 := by unfold CapMetric.weight; linarith [Complex.normSq_nonneg p.1]
  have hp₂ : ‖p.2‖≤L := (le_mul_of_one_le_right (norm_nonneg _) hweight).trans hL
  have pk : p∈closedBall (0:C2) (max 1 L) := by
    rw [mem_closedBall,dist_zero_right]; exact max_le (hp₁.trans (le_max_left _ _)) (hp₂.trans (le_max_right _ _))
  have hd' := hfit.trans (min_le_left d 1)
  refine ⟨b,s,p,hy,hp,?_,?_⟩
  · intro O w h U J hh hf; exact est O w hh (hf.trans hd')
  · intro x hx
    have xk:=closedBall_subset_closedBall (hfit.trans (min_le_right d 1)) hx
    let z:=CenteredCap.location p x
    obtain ⟨f,hf,_⟩:=cubes x (closedBall_subset_closedBall hd' hx)
    have rad : radiusSq z≤V := (le_abs_self _).trans (hV (p,x) ⟨pk,xk⟩)
    have pure : P.a^2*radiusSq z<P.S := ((mul_le_mul_of_nonneg_left (rad.trans (le_max_right _ _))
      (sq_nonneg P.a)).trans_lt hsmall).trans_le (min_le_left _ _)
    refine ⟨f,hf,?_⟩
    intro w
    have H:=cmp p pk x xk (capNormal P.a δ w b s z)
    change l*(capDual (EHMaximum.Q 1 z) 1 z _/_)≤_ ∧ _≤u*(capDual (EHMaximum.Q 1 z) 1 z _/_) at H
    rw [unit_dual,cap_mass P δ w b s z f hf.symm pure] at H
    apply compared_of_bounds hl (mass_nonneg _ _ _ _) (sumSquares_nonneg _ _) _ _ hK
    · exact (coreReal_square _ _ _ _ _ _ _).symm ▸ H.1
    · exact (coreReal_square _ _ _ _ _ _ _).symm ▸ H.2

private theorem shell_patches (δ : ℝ) {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ τ d C K : ℝ, 0<τ ∧ 0<d ∧ 0<C ∧ 0<K ∧ ∀ (P : BackgroundScale) (b : Tip) (y : Resolved)
      {d' K' : ℝ}, d'≤d → K≤K' → radius b (blowdown y)<gateRadius →
      denominator b (blowdown y)<coreRadius^2/4 → 0<denominator b (blowdown y) →
      (P.a/Real.sqrt (denominator b (blowdown y)))^4≤τ → ShellPatch P δ α d' C K' y := by
  obtain ⟨t₀,d,C,ht,hd,hC,old⟩:=shell_cover hα hα'
  obtain ⟨t₁,l,u,ht₁,hl,hu,cmp⟩:=shell_comparison δ
  obtain ⟨v,hv,_,ringCubes⟩:=center_cubes
  refine ⟨min t₀ t₁,min d v,C,max l⁻¹ u,lt_min ht ht₁,lt_min hd hv,hC,lt_max_of_lt_right hu,?_⟩
  intro P b y d' K' hfit hK hr hden pos hrel
  let r:=Real.sqrt (denominator b (blowdown y))
  have rp : 0<r := Real.sqrt_pos.mpr pos
  obtain ⟨s,z,hy,hz,unit,est,cubes⟩:=old P b y hr hden pos (hrel.trans (min_le_left _ _))
  have cz : z∈centers := by change 1/2≤flatNorm z ∧ flatNorm z≤2; rw [unit]; norm_num
  have hd':=hfit.trans (min_le_left d v)
  refine ⟨b,s,r,z,rp,hy,hz,unit,?_,?_⟩
  · intro O w h U J hh hf; exact est O w hh (hf.trans hd')
  · intro x hx
    let q:=location z x
    obtain ⟨q₀,q₁⟩:=ringCubes z cz x (closedBall_subset_closedBall (hfit.trans (min_le_right _ _)) hx)
    obtain ⟨hq,f,hf,_⟩:=cubes x (closedBall_subset_closedBall hd' hx)
    refine ⟨hq,f,hf,?_⟩
    have lead' : lead s (r • q)≠0 := by
      have e : lead s (r • q)=r • lead s q := by cases s <;> rfl
      rw [e]; exact smul_ne_zero rp.ne' hq
    intro w
    have H:=cmp ((P.a/r)^4) ⟨by positivity,hrel.trans (min_le_right _ _)⟩ (r^2/P.S)
      (div_nonneg (sq_nonneg _) P.hS.le) q q₀.le q₁.le (coneNormal r δ w b s q)
    dsimp only at H
    rw [shell_mass P δ w b s rp q f hf.symm lead' (lt_trans (by norm_num) q₀)] at H
    apply compared_of_bounds hl (mass_nonneg _ _ _ _) (sumSquares_nonneg _ _) _ _ hK
    · exact (shellReal_square _ _ _ _ _ _ _).symm ▸ H.1
    · exact (shellReal_square _ _ _ _ _ _ _).symm ▸ H.2

private theorem exterior_mono {s t : ℝ} (hl : s≤t) : exterior t⊆exterior s := by
  intro y hy b hb
  exact hy b ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_left hl (by norm_num))⟩

private theorem window_patches (δ : ℝ) {α : ℝ} (hα : 0<α) (hα' : α<1)
    (P₀ : BackgroundScale) (h₀ : P₀.S≤coreRadius^2/32) :
    ∃ d C K : ℝ, 0<d ∧ 0<C ∧ 0<K ∧ ∀ (P : BackgroundScale) (y : Resolved) {d' K' : ℝ},
      d'≤d → K≤K' → P.S≤P₀.S → P.a≤1 → blowdown y∉nearTips → WindowPatch P δ α d' C K' y := by
  obtain ⟨d,C,hd,hC,old⟩:=exterior_windows hα hα'
  obtain ⟨l,u,hl,_,hbound⟩:=outer_fourth_bounds P₀.hS
  rcases (Icc l u).eq_empty_or_nonempty with hem|hn
  · refine ⟨d,C,1,hd,hC,one_pos,?_⟩
    intro P y d' K' hfit hK small a1 hy
    obtain ⟨_,t,p,hp,fy,cubes⟩:=old P₀ h₀ y hy
    obtain ⟨f,_,hf,_⟩:=cubes 0 (mem_closedBall_self hd.le)
    have havept : fourth P.a (windowParam t f)∈Icc l u := hbound P.ha.le a1 _ hf
    rw [hem] at havept
    exact havept.elim
  have pos (x : ℝ) (hx : x∈Icc l u) := hl.trans_le hx.1
  have cont : ContinuousOn (fun x : ℝ => x^(δ/2)) (Icc l u) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (pos x hx).ne')
  obtain ⟨a,ha,lower⟩:=isCompact_Icc.exists_isMinOn hn cont
  obtain ⟨v,hv,upper⟩:=isCompact_Icc.exists_isMaxOn hn cont
  have ap:=Real.rpow_pos_of_pos (pos _ ha) (δ/2)
  have vp:=Real.rpow_pos_of_pos (pos _ hv) (δ/2)
  refine ⟨d,C,max (a^(δ/2))⁻¹ (v^(δ/2)),hd,hC,lt_max_of_lt_right vp,?_⟩
  intro P y d' K' hfit hK small a1 hy
  obtain ⟨est,t,p,hp,fy,cubes⟩:=old P₀ h₀ y hy
  refine ⟨?_,t,p,hp,fy,?_⟩
  · intro O w h U J hh hf; exact est O w hh (hf.trans hfit)
  · intro x hx
    obtain ⟨f,hf,ex,_⟩:=cubes x (closedBall_subset_closedBall hfit hx)
    have ex' := exterior_mono small ex
    refine ⟨f,hf,ex',?_⟩
    intro w
    let z:=windowParam t f
    have mem:=hbound P.ha.le a1 z ex
    have wp:=Real.rpow_pos_of_pos (fourth_pos P.ha z) (δ/2)
    have eqn : sumSquares (windowReal t w) x=(fourth P.a z)^(δ/2)*mass P δ w z := by
      have du : dualSquare P z (w z)=flatNorm (chartCoeffs ((ChartIndex.window t).atParam f) (w z)) :=
        dual_in_frame P ((ChartIndex.window t).atParam f) ex' (w z)
      rw [windowReal_square,←hf,representative_at w (.window t) f,mass,du]
      change _=(fourth P.a z)^(δ/2)*(flatNorm _/(fourth P.a z)^(δ/2))
      field_simp [wp.ne']
      rfl
    have nn:=mass_nonneg P δ w z
    apply compared_of_bounds ap nn (sumSquares_nonneg _ _) _ _ hK
    · rw [eqn]; exact mul_le_mul_of_nonneg_right ((isMinOn_iff.mp lower) _ mem) nn
    · rw [eqn]; exact mul_le_mul_of_nonneg_right ((isMaxOn_iff.mp upper) _ mem) nn

private theorem small_scales (B G : ℝ) (hG : 0<G) :
    ∃ ε : ℝ, 0<ε ∧ ∀ R∈Ioo (0:ℝ) ε, ∃ P : BackgroundScale, P.a=R^8 ∧ P.S=R^2 ∧
      P.a^2*B<min P.S (coreRadius^2) ∧ P.S≤G ∧ P.a≤1 := by
  obtain ⟨ε,hε,scales⟩:=small_background_scales
  have c₁ : Continuous (fun R : ℝ => R^14*B) := by fun_prop
  have c₂ : Continuous (fun R : ℝ => R^16*B) := by fun_prop
  have c₃ : Continuous (fun R : ℝ => R^2) := by fun_prop
  have c₄ : Continuous (fun R : ℝ => R^8) := by fun_prop
  have e₁ : ∀ᶠ R : ℝ in 𝓝 0, R^14*B<1 := c₁.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have e₂ : ∀ᶠ R : ℝ in 𝓝 0, R^16*B<coreRadius^2 := c₂.continuousAt.eventually_lt continuousAt_const (by core_bound)
  have e₃ : ∀ᶠ R : ℝ in 𝓝 0, R^2<G := c₃.continuousAt.eventually_lt continuousAt_const (by simpa using hG)
  have e₄ : ∀ᶠ R : ℝ in 𝓝 0, R^8<1 := c₄.continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨η,hη,H⟩:=Metric.mem_nhds_iff.mp (e₁.and (e₂.and (e₃.and e₄)))
  refine ⟨min ε η,lt_min hε hη,?_⟩
  intro R hR
  obtain ⟨P,ha,hS⟩:=scales R ⟨hR.1,hR.2.trans_le (min_le_left _ _)⟩
  have h:=H (show R∈ball (0:ℝ) η by simpa [Real.dist_eq,abs_of_pos hR.1] using hR.2.trans_le (min_le_right _ _))
  refine ⟨P,ha,hS,?_,hS ▸ h.2.2.1.le,ha ▸ h.2.2.2.le⟩
  rw [ha,hS]
  apply lt_min
  · calc (R^8)^2*B=(R^14*B)*R^2 := by ring
         _ < 1*R^2 := mul_lt_mul_of_pos_right h.1 (sq_pos_of_pos hR.1)
         _ = _ := one_mul _
  · simpa only [←pow_mul] using h.2.1

/-- All constants precede the degeneration parameter, the K3 point and
the field. Each comparison holds throughout the same cube as the Hodge
interior estimate, also for cubes containing an exceptional point. -/
theorem weighted_surface_cover (δ : ℝ) {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ ε d C₁ C₂ C₃ K : ℝ, 0<ε ∧ 0<d ∧ 0<C₁ ∧ 0<C₂ ∧ 0<C₃ ∧ 0<K ∧
      ∀ R∈Ioo (0:ℝ) ε, ∃ P : BackgroundScale, P.a=R^8 ∧ P.S=R^2 ∧ ∀ y : Resolved,
        CorePatch P δ α d C₁ K y ∨ ShellPatch P δ α d C₂ K y ∨ WindowPatch P δ α d C₃ K y := by
  obtain ⟨τ,d₂,C₂,K₂,hτ,hd₂,hC₂,hK₂,shell⟩:=shell_patches δ hα hα'
  let η:=min 1 τ
  have hp : 0<η := lt_min one_pos hτ
  let L:=η⁻¹
  obtain ⟨B,d₁,C₁,K₁,_,hd₁,hC₁,hK₁,core⟩:=core_patches L δ hα hα'
  obtain ⟨ε₀,h₀,refScale⟩:=small_scales 1 (coreRadius^2/32) (by core_bound)
  obtain ⟨P₀,_,_,_,refFit,_⟩:=refScale (ε₀/2) ⟨half_pos h₀,half_lt_self h₀⟩
  obtain ⟨d₃,C₃,K₃,hd₃,hC₃,hK₃,win⟩:=window_patches δ hα hα' P₀ refFit
  obtain ⟨ε,hε,H⟩:=small_scales B P₀.S P₀.hS
  let d:=min d₁ (min d₂ d₃)
  let K:=max K₁ (max K₂ K₃)
  refine ⟨ε,d,C₁,C₂,C₃,K,hε,lt_min hd₁ (lt_min hd₂ hd₃),hC₁,hC₂,hC₃,lt_max_of_lt_left hK₁,?_⟩
  intro R hR
  obtain ⟨P,ha,hS,small,fit,a1⟩:=H R hR
  refine ⟨P,ha,hS,?_⟩
  intro y
  by_cases near : blowdown y∈nearTips
  · obtain ⟨b,hr,hden⟩:=mem_iUnion.mp near
    let den:=denominator b (blowdown y)
    by_cases inner : den≤P.a^2*L
    · exact Or.inl (core P b y (min_le_left _ _) (le_max_left _ _) hr
        (hden.trans (by core_bound)) inner small)
    · have larger:=lt_of_not_ge inner
      have pos : 0<den := (mul_pos (sq_pos_of_pos P.ha) (inv_pos.mpr hp)).trans larger
      let r:=Real.sqrt den
      have rsq : r^2=den := Real.sq_sqrt pos.le
      have ratio : (P.a/r)^2≤η := by
        rw [div_pow,rsq]
        apply (div_le_iff₀ pos).mpr
        calc P.a^2=η*(P.a^2*L) := by dsimp [L]; field_simp [hp.ne']
             _ ≤ _ := mul_le_mul_of_nonneg_left larger.le hp.le
      have unit := ratio.trans (min_le_left 1 τ)
      have rel : (P.a/r)^4≤τ := by
        calc (P.a/r)^4=((P.a/r)^2)^2 := by ring
             _ ≤ (P.a/r)^2 := by rw [pow_two]; exact mul_le_of_le_one_right (sq_nonneg _) unit
             _ ≤ τ := ratio.trans (min_le_right _ _)
      exact Or.inr (Or.inl (shell P b y ((min_le_right _ _).trans (min_le_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)) hr hden pos rel))
  · exact Or.inr (Or.inr (win P y ((min_le_right _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) fit a1 near))

end Ricci5.Kummer.FibreWeight
