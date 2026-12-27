import Ricci5.KummerRegularPrimitive
import Ricci5.KummerTranslatedWindows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Pull a real Kummer covector to the regular universal coordinates. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open Hopf FibreWeight
open private translated_param from Ricci5.KummerTranslatedWindows
open private mk_neg mirrored from Ricci5.KummerTorusWeightLimit

def liftCoeff (a : RealCovector) (t : Torus) := covChart a (.window t) 0

def liftedOne (a : RealCovector) : One C2 ℝ := liftCoeff a ∘ periods

theorem liftCoeff_translate (a : RealCovector) (t : Torus) {z : C2} (hz : z ∈ windowDomain t) :
    liftCoeff a (t+periods z) = covChart a (.window t) z := by
  let t' := t+periods z
  let i := ChartIndex.window t
  let j := ChartIndex.window t'
  let f : windowDomain t := ⟨z,hz⟩
  let g : windowDomain t' := ⟨0,window_origin (window_regular t f)⟩
  let : Nonempty i.domain := ⟨f⟩
  let : Nonempty j.domain := ⟨g⟩
  let y := windowParam t f
  have atY : windowParam t' g=y := (translated_param t z f g (by change 0=z-z; simp)).symm
  let F : SurfaceFrame y := i.atParam f
  let G : SurfaceFrame y := ⟨j,g,atY⟩
  have near : ∀ᶠ v : C2 in 𝓝 z, v-z∈j.domain :=
    (j.domain_open.preimage (continuous_id.sub continuous_const)).mem_nhds
      (show z-z∈j.domain by rw [sub_self]; exact g.property)
  have germ : (j.chart ∘ i.chart.symm) =ᶠ[𝓝 z] (fun v => v-z) := by
    filter_upwards [i.domain_open.mem_nhds f.property,near] with v hi hj
    let v₁ : i.domain := ⟨v,hi⟩
    let v₂ : j.domain := ⟨v-z,hj⟩
    have same : i.param v₁=j.param v₂ := translated_param t z v₁ v₂ rfl
    change j.chart (i.chart.symm v₁.val)=v₂.val
    rw [i.chart_symm_param,same,j.chart_param]
  have de (v : C2) : fderiv ℝ (G.chart ∘ F.chart.symm) f.val v=v := by
    rw [show fderiv ℝ (G.chart ∘ F.chart.symm) f.val=_ from germ.fderiv_eq (𝕜:=ℝ)]
    have H : HasFDerivAt (fun v : C2 => v-z) (ContinuousLinearMap.id ℝ C2) z :=
      (hasFDerivAt_id (𝕜:=ℝ) z).sub_const z
    rw [H.fderiv]; rfl
  have h := (covChart_pull a F G).eq_of_nhds
  unfold pullOne at h
  rw [RadialHodge.transition_value F G] at h
  apply ContinuousLinearMap.ext
  intro v
  have he := congrArg (fun l : C2 →L[ℝ] ℝ => l v) h
  dsimp only [ContinuousLinearMap.comp_apply] at he
  rw [show F.parameter.val=f.val from rfl,de] at he
  exact he.symm

theorem liftCoeff_odd (a : RealCovector) {t : Torus} (ht : quotientPoint t ∈ regular) :
    liftCoeff a (-t) = -liftCoeff a t := by
  let i:=ChartIndex.window t
  let j:=ChartIndex.window (-t)
  have ht' : quotientPoint (-t)∈regular := (mk_neg t).symm ▸ ht
  let f : windowDomain t:=⟨0,window_origin ht⟩
  let g : windowDomain (-t):=⟨0,window_origin ht'⟩
  let : Nonempty i.domain:=⟨f⟩
  let : Nonempty j.domain:=⟨g⟩
  let y:=windowParam t f
  have atY : windowParam (-t) g=y := (mirrored t f g (by change 0= -(0:C2); simp)).symm
  let F : SurfaceFrame y:=i.atParam f
  let G : SurfaceFrame y:=⟨j,g,atY⟩
  have near : ∀ᶠ v : C2 in 𝓝 0, -v∈j.domain :=
    ((j.domain_open.preimage continuous_neg).mem_nhds (by change -(0:C2)∈j.domain; rw [neg_zero]; exact g.property))
  have germ : (j.chart ∘ i.chart.symm) =ᶠ[𝓝 (0:C2)] (fun v => -v) := by
    filter_upwards [i.domain_open.mem_nhds f.property,near] with v hi hj
    let v₁ : i.domain:=⟨v,hi⟩
    let v₂ : j.domain:=⟨-v,hj⟩
    have same : i.param v₁=j.param v₂ := mirrored _ _ _ rfl
    change j.chart (i.chart.symm v₁.val)=v₂.val
    rw [i.chart_symm_param,same,j.chart_param]
  have de (v : C2) : fderiv ℝ (G.chart ∘ F.chart.symm) f.val v= -v := by
    rw [show fderiv ℝ (G.chart ∘ F.chart.symm) f.val=_ from germ.fderiv_eq (𝕜:=ℝ)]
    have H : HasFDerivAt (fun v : C2 => -v) (-(ContinuousLinearMap.id ℝ C2)) 0 :=
      (hasFDerivAt_id (𝕜:=ℝ) _).neg
    rw [H.fderiv]; rfl
  have h := (covChart_pull a F G).eq_of_nhds
  unfold pullOne at h
  rw [RadialHodge.transition_value F G] at h
  apply ContinuousLinearMap.ext
  intro v
  have he := congrArg (fun l : C2 →L[ℝ] ℝ => l v) h
  dsimp only [ContinuousLinearMap.comp_apply] at he
  rw [show F.parameter.val=f.val from rfl,de,map_neg] at he
  exact (neg_neg _).symm.trans (congrArg Neg.neg he.symm)

theorem liftedOne_closed {a : RealCovector} (ha : SmoothCovector a) (hc : ClosedCovector a) :
    ClosedOn (liftedOne a) freeCover := by
  intro x hx
  let t := periods x
  let i := ChartIndex.window t
  let p : i.domain := ⟨0,window_origin hx⟩
  let F := i.atParam p
  let T := fun z : C2 => z - x
  have dt : HasFDerivAt T (ContinuousLinearMap.id ℝ C2) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).sub_const x
  have e : T x = F.parameter.val := sub_self _
  have h : liftedOne a =ᶠ[𝓝 x] (covChart a i ∘ T) := by
    filter_upwards [dt.continuousAt.preimage_mem_nhds
      (i.domain_open.mem_nhds (show T x ∈ i.domain from e.symm ▸ p.property))] with z hz
    have eq : t+periods (T z)=periods z := by simp [T,t,map_sub]
    change liftCoeff a (periods z) = covChart a i (T z)
    rw [←eq,liftCoeff_translate a t hz]
  have sm : DifferentiableAt ℝ (covChart a i) (T x) := by
    rw [e]; exact (ha F).differentiableAt (by simp)
  have dif := (sm.comp x dt.differentiableAt).congr_of_eventuallyEq h
  refine ⟨dif,?_⟩
  have cl := hc F
  ext v
  have hv : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv,dOne_apply dif,h.fderiv_eq,fderiv_comp _ sm dt.differentiableAt,dt.fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,e]
  exact (dOne_apply ((ha F).differentiableAt (by simp)) (v 0) (v 1)).symm.trans
    (congrArg (fun B : Two => B ![v 0,v 1]) cl)


theorem freeCover_open : IsOpen freeCover := by
  rw [freeCover_cross]
  apply latticeChange.symm.isOpenMap
  exact (freePlane_open.prod isOpen_univ).union (isOpen_univ.prod freePlane_open)

theorem freeCover_connected : IsConnected freeCover := by
  obtain ⟨z,hz⟩ := freePlane_connected.nonempty
  rw [freeCover_cross]
  apply IsConnected.image _ _ latticeChange.symm.continuous.continuousOn
  exact IsConnected.union ⟨(z,z),⟨hz,mem_univ _⟩,mem_univ _,hz⟩
    (freePlane_connected.prod isConnected_univ) (isConnected_univ.prod freePlane_connected)

theorem potential_reflection {a : RealCovector} {f : C2 → ℝ}
    (hf : PrimitiveOn (liftedOne a) freeCover f) {p : C2} (hp : periods p = 0)
    {x : C2} (hx : x ∈ freeCover) : f (p - x) = f x := by
  have inv (z : C2) (hz : z ∈ freeCover) : p-z ∈ freeCover := by
    change quotientPoint (periods (p-z)) ∈ regular
    rw [map_sub,hp,zero_sub,mk_neg]
    exact hz
  have hg : PrimitiveOn (liftedOne a) freeCover (fun z => f (p-z)) := by
    intro z hz
    have d : HasFDerivAt (fun v : C2 => p-v) (-(ContinuousLinearMap.id ℝ C2)) z :=
      (hasFDerivAt_id (𝕜:=ℝ) z).const_sub p
    have eq : (liftedOne a (p-z)).comp (-(ContinuousLinearMap.id ℝ C2)) = liftedOne a z := by
      apply ContinuousLinearMap.ext
      intro u
      simp only [liftedOne,comp_apply,map_sub,hp,zero_sub,liftCoeff_odd a hz,
        ContinuousLinearMap.comp_apply]
      simp
    rw [←eq]
    exact (hf _ (inv z hz)).comp z d
  obtain ⟨c,hc⟩ := primitive_match hg hf (by rw [inter_self]; exact freeCover_open)
    (by rw [inter_self]; exact freeCover_connected.isPreconnected)
  have e := hc x ⟨hx,hx⟩
  have e' := hc (p-x) ⟨inv x hx,inv x hx⟩
  rw [sub_sub_cancel] at e'
  linarith

end Ricci5.Kummer.Forms.IndependentMarking
