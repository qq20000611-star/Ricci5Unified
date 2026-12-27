import Ricci5.KummerMarkedFormTransitions
import Ricci5.KummerTriplePeriods

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Three-component marked closed forms on the fixed compact Kummer resolution.
All tangent pairings are evaluated through the actual atlas. The exterior
triple keeps the fixed marking, while its periods on the sixteen exceptional
curves can vary through the allowed band. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame

structure Marking where
  scale : BackgroundScale
  rotation : ℍ
  unit : Quaternion.normSq rotation=1
  band : -(1/2:ℝ)≤rotation.re
  fits : scale.a^2≤scale.S

namespace Marking

def field (M : Marking) (e : ℍ) : ChartIndex → PairField C2
  | i@(.window _) => fun x v w => dOne (referenceOne M.scale i e) x ![v,w]
  | .cap b s => capField M.scale M.rotation e b s

theorem field_exact (M : Marking) (e : ℍ) (i : ChartIndex) (x : C2) : LocallyExact (M.field e i) x := by
  cases i with
  | window t => exact locallyExact_dOne (referenceOne_smooth M.scale (.window t) e) x
  | cap b s => exact cap_locally_exact M.scale M.unit M.band e b s x

theorem field_exterior (M : Marking) {e : ℍ} (he : e.re=0) (i : ChartIndex) (p : i.domain)
    (hx : i.param p∈exterior M.scale.S) (v w : C2) :
    M.field e i p.val v w=dOne (referenceOne M.scale i e) p.val ![v,w] := by
  cases i with
  | window => rfl
  | cap b s => exact cap_outer_reference M.scale M.fits M.unit M.band he b s (exterior_cap_flat M.scale.fit b s p hx) v w

private theorem caps_agree (M : Marking) (e : ℍ) (b c : Tip) (s t : Bool)
    [Nonempty (ChartIndex.cap b s).domain] [Nonempty (ChartIndex.cap c t).domain]
    (p u : affineDomain) (he : chartParam b s p=chartParam c t u) (v w : C2) :
    let i := ChartIndex.cap b s
    let j := ChartIndex.cap c t
    let D := fderiv ℂ (j.chart ∘ i.chart.symm) p.val
    M.field e j u.val (D v) (D w)=M.field e i p.val v w := by
  let i := ChartIndex.cap b s
  let j := ChartIndex.cap c t
  have same : i.param p=j.param u := he
  have hx : p.val∈i.chart.target := i.chart_target.symm ▸ p.property
  have hj : i.chart.symm p.val∈j.chart.source := by
    rw [i.chart_symm_param p,same]; exact j.param_mem_source u
  obtain ⟨hbc,_,hg⟩ := cap_chart_formula b c s t hx hj
  subst c
  have hval : ((ChartIndex.cap b t).chart ∘ i.chart.symm) p.val=u.val := by
    rw [comp_apply,i.chart_symm_param p,same]
    exact (ChartIndex.cap b t).chart_param u
  have hv := hg.self_of_nhds.symm.trans hval
  have hrad : radiusSq p.val=radiusSq u.val := by
    rw [←(cap_radius_data b s p).2,he,(cap_radius_data b t u).2]
  by_cases inner : radiusSq p.val<M.scale.a^2
  · have hu : radiusSq u.val<M.scale.a^2 := hrad ▸ inner
    change capField _ _ _ _ _ _ _ _=capField _ _ _ _ _ _ _ _
    rw [cap_inner M.scale M.rotation e b t hu,cap_inner M.scale M.rotation e b s inner]
    exact reference_transform M.scale _ (.cap b s) (.cap b t) p u he (mem_univ _) (mem_univ _) v w
  · have hk : p.val.2≠0 := by
      intro h; apply inner; simpa [radiusSq,h] using sq_pos_of_pos M.scale.ha
    have hk' : u.val.2≠0 := by
      intro h; apply inner; rw [hrad]; simpa [radiusSq,h] using sq_pos_of_pos M.scale.ha
    change capField _ _ _ _ _ _ _ _=capField _ _ _ _ _ _ _ _
    rw [hg.fderiv_eq (𝕜:=ℂ)]
    by_cases hst : s=t
    · subst t
      have hid : capChange s s=id := by funext z; simp [capChange]
      rw [hid] at hv ⊢
      rw [←hv]; simp
    · have ht : t=(!s) := by cases s <;> cases t <;> simp_all
      have hF : capChange s t=affineChange := by funext z; simp [capChange,hst]
      rw [hF] at hv ⊢
      have h₁ : p.val.1≠0 := by
        intro hz; apply hk'
        rw [←hv]; simp [affineChange,hz]
      rw [←hv,ht]
      exact cap_affine_regular M.scale M.unit M.band e b s h₁ hk v w

theorem field_transform (M : Marking) {e : ℍ} (h0 : e.re=0) (i j : ChartIndex) [Nonempty i.domain]
    [Nonempty j.domain] (p : i.domain) (u : j.domain) (he : i.param p=j.param u)
    (hi : i.param p∈i.active M.scale.S) (hj : j.param u∈j.active M.scale.S) (v w : C2) :
    let D := fderiv ℂ (j.chart ∘ i.chart.symm) p.val
    M.field e j u.val (D v) (D w)=M.field e i p.val v w := by
  dsimp only
  by_cases hx : i.param p∈exterior M.scale.S
  · rw [field_exterior M h0 i p hx,field_exterior M h0 j u (he ▸ hx)]
    exact reference_transform M.scale e i j p u he hi hj v w
  · cases i with
    | window => exact (hx hi).elim
    | cap b s =>
      cases j with
      | window => exact (hx (he.symm ▸ hj)).elim
      | cap c t => exact caps_agree M e b c s t p u he v w

def form (M : Marking) (e : ℍ) (y : Resolved) (v w : SurfaceTangent y) : ℝ :=
  let F := M.scale.frame y
  M.field e F.index F.parameter.val (F.components v) (F.components w)

theorem form_in_frame (M : Marking) {e : ℍ} (he : e.re=0) {y : Resolved} (F : SurfaceFrame y)
    (hf : y∈F.index.active M.scale.S) (v w : SurfaceTangent y) :
    M.form e y v w=M.field e F.index F.parameter.val (F.components v) (F.components w) := by
  let G := M.scale.frame y
  change M.field e G.index G.parameter.val (G.components v) (G.components w)=_
  rw [F.components_change G v,F.components_change G w]
  exact @field_transform _ M e he F.index G.index ⟨F.parameter⟩ ⟨G.parameter⟩ _ _
    (F.at_point.trans G.at_point.symm) (F.at_point.symm ▸ hf) (G.at_point.symm ▸ M.scale.frame_active y) _ _

theorem form_in_chart (M : Marking) {e : ℍ} (he : e.re=0) (i : ChartIndex) (p : i.domain)
    (hf : i.param p∈i.active M.scale.S) (v w : C2) :
    M.form e (i.param p) ((i.atParam p).components.symm v) ((i.atParam p).components.symm w)=
      bundled (M.field e i) p.val ![v,w] := by
  rw [form_in_frame M he (i.atParam p) hf,bundled_apply (M.field_exact e i p)]
  simp [ChartIndex.atParam]

theorem smooth_closed (M : Marking) (e : ℍ) (i : ChartIndex) :
    ContDiff ℝ (⊤ : ℕ∞) (bundled (M.field e i)) ∧ extDeriv (bundled (M.field e i))=0 :=
  ⟨contDiff_iff_contDiffAt.mpr (fun x => (M.field_exact e i x).smooth),
    funext fun x => (M.field_exact e i x).closed⟩

theorem form_on_bolt (M : Marking) {e : ℍ} (he : e.re=0) (b : Tip) (side : Bool) (s : ℂ)
    (v w : SurfaceTangent (exceptionalLine b side s)) :
    M.form e (exceptionalLine b side s) v w =
      reference M.scale (star M.rotation*e*M.rotation) (exceptionalLine b side s) v w := by
  let i := ChartIndex.cap b side
  let p := boltParameter s
  let F := i.atParam p
  have hp : i.param p∈i.active M.scale.S := mem_univ _
  have hsmall : radiusSq p.val<M.scale.a^2 := by simpa [p,boltParameter,radiusSq] using sq_pos_of_pos M.scale.ha
  change M.form e (i.param p) v w=reference M.scale _ (i.param p) v w
  calc
    _ = M.field e i p.val (F.components v) (F.components w) := form_in_frame M he F hp v w
    _ = dOne (referenceOne M.scale i (star M.rotation*e*M.rotation)) p.val ![F.components v,F.components w] :=
      cap_inner M.scale M.rotation e b side hsmall _ _
    _ = _ := by
      have eqn := reference_chart M.scale i p hp (star M.rotation*e*M.rotation) (F.components v) (F.components w)
      let v₀ : SurfaceTangent (i.param p) := v
      let w₀ : SurfaceTangent (i.param p) := w
      have ev : F.components.symm (F.components v₀)=v₀ := F.components.symm_apply_apply _
      have ew : F.components.symm (F.components w₀)=w₀ := F.components.symm_apply_apply _
      exact eqn.symm.trans (congrArg₂ (reference M.scale (star M.rotation*e*M.rotation) (i.param p)) ev ew)

end Marking

/-- One global marked triple realizes the entire prescribed vector, at every
one of the sixteen exceptional curves, in the unchanged exterior atlas. -/
theorem small_marked_triple : ∃ η : ℝ, 0<η ∧ ∀ p : Period, 0<horizontal p →
    |p 2|≤magnitude p/2 → magnitude p<η → ∃ M : Marking,
    M.rotation=PeriodFrame.lift p ∧ Real.pi*M.scale.a^2=magnitude p ∧ M.scale.S^4=M.scale.a ∧
    ∀ (b : Tip) (side : Bool) (i : Fin 3),
      (∫ s : ℂ, let L := mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) s
        M.form (component i) (exceptionalLine b side s) (L (1:ℂ)) (L Complex.I))=p i := by
  obtain ⟨η,hη,h⟩ := small_period_realization
  refine ⟨η,hη,fun p hh hb hsmall => ?_⟩
  obtain ⟨P,hP,hS,hfit,hper⟩ := h p hh hsmall
  have hm : 0<magnitude p := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))
  let M : Marking := ⟨P,PeriodFrame.lift p,lift_unit hh,lift_re_lower hh
    (by rw [abs_div,abs_of_pos hm,div_le_iff₀ hm]; linarith),hfit⟩
  refine ⟨M,rfl,hP,hS,?_⟩
  intro b side i
  simp_rw [M.form_on_bolt (e:=component i) (by rfl)]
  exact hper b side i

end Ricci5.Kummer.Forms
