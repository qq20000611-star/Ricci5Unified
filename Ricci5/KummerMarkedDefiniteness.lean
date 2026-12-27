import Ricci5.KummerMarkedTriple
import Ricci5.KummerTripleWedge
import Ricci5.KummerMarkingJacobian

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Definiteness of the global marked triple and its wedge defect. On the
regular cap the ordered frame is transported by the actual derivative of
the marking. One frame works simultaneously for every period direction. -/
noncomputable section
open Function Set Filter Topology
open scoped Quaternion
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame

private theorem lift_injective (s : Bool) {p : C2} (hk : p.2≠0) :
    Injective (fderiv ℝ (capLift s p.2) p) := by
  let f := capLift s p.2
  have hn : lead s (f p)≠0 := by
    change lead s (flatPair s p.1 (localRoot p.2 p.2))≠0
    rw [lead_flatPair,localRoot_center hk]; exact root_ne_zero hk
  have h := (lift_encode_germ s hk hk).fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp p (((encode_analytic s hn).restrict_scalars ℝ).differentiableAt (by simp))
    (((capLift_analytic s hk).restrict_scalars ℝ).differentiableAt (by simp)), fderiv_id] at h
  have hi (v : C2) : fderiv ℝ (encodeFlat s) (f p) (fderiv ℝ f p v)=v :=
    congrArg (fun l : C2 →L[ℝ] C2 => l v) h
  exact (show LeftInverse (fderiv ℝ (encodeFlat s) (f p)) (fderiv ℝ f p) from hi).injective

private theorem encode_injective (s : Bool) {x : C2} (hx : lead s x≠0) :
    Injective (fderiv ℝ (encodeFlat s) x) := by
  rw [((encode_analytic s hx).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
  change Injective (fderiv ℂ (encodeFlat s) x)
  intro v w h
  by_contra hne
  have hzero : fderiv ℂ (encodeFlat s) x (v-w)=0 := by rw [map_sub,h,sub_self]
  have he := (encode_pullbacks s hx).2.2 (v-w)
  rw [hzero] at he
  have hneg := flatNorm_positive (sub_ne_zero.mpr hne)
  simp [energy,vertical] at he
  linarith

private theorem twist_injective (P : BackgroundScale) {q : ℍ} (hq : Quaternion.normSq q=1)
    (hr : -(1/2:ℝ)≤q.re) (x : C2) : Injective (fderiv ℝ (twist P.a q) x) := by
  have he : twist P.a (star q) ∘ twist P.a q=id := by
    funext y; simp [comp_apply,twist,undo_turn P.a hq hr]
  have h := congrArg (fun g : C2 → C2 => fderiv ℝ g x) he
  have hb := (twist_smooth P.ha ((Quaternion.normSq_star q).trans hq) (by simpa using hr)).differentiable (by norm_num)
  have hf := (twist_smooth P.ha hq hr).differentiable (by norm_num)
  change fderiv ℝ (twist P.a (star q) ∘ twist P.a q) x=fderiv ℝ id x at h
  rw [fderiv_comp x (hb _) (hf _),fderiv_id] at h
  exact (show LeftInverse (fderiv ℝ (twist P.a (star q)) (twist P.a q x)) (fderiv ℝ (twist P.a q) x) from
    fun v => congrArg (fun l : C2 →L[ℝ] C2 => l v) h).injective

private def asEquiv (D : C2 →L[ℝ] C2) (hi : Injective D) : C2 ≃L[ℝ] C2 :=
  (LinearEquiv.ofBijective D.toLinearMap ⟨hi,(LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp hi⟩).toContinuousLinearEquiv

namespace Marking

theorem cap_transport_volume (M : Marking) (b : Tip) (side : Bool) (x : C2) :
    ∃ (t : Bool) (y : C2) (A : C2 ≃L[ℝ] C2), A.toContinuousLinearMap.toLinearMap.det=1 ∧ radiusSq y=radiusSq x ∧ ∀ e v w,
      M.field e (.cap b side) x v w =
        dOne (referenceOne M.scale (.cap b t) (star M.rotation*e*M.rotation)) y ![A v,A w] := by
  by_cases hk : x.2=0
  · refine ⟨side,x,ContinuousLinearEquiv.refl ℝ C2,LinearMap.det_id,rfl,fun e v w => ?_⟩
    exact cap_inner M.scale M.rotation e b side (by simpa [radiusSq,hk] using sq_pos_of_pos M.scale.ha) v w
  · let L := capLift side x.2
    let T := twist M.scale.a (star M.rotation)
    have hu := (Quaternion.normSq_star M.rotation).trans M.unit
    have ht : -(1/2:ℝ)≤(star M.rotation).re := by simpa using M.band
    have hr : flatNorm (T (L x))=radiusSq x := (twist_norm _ hu ht _).trans (lift_norm side hk hk)
    obtain ⟨s,hs⟩ : ∃ s, lead s (T (L x))≠0 := by
      by_contra! h
      have ha : (T (L x)).1=0 := h false
      have hb : (T (L x)).2=0 := h true
      have hpos := hr.symm ▸ radiusSq_pos hk
      simp [flatNorm,ha,hb] at hpos
    let f := encodeFlat s
    let D := (fderiv ℝ f (T (L x))).comp ((fderiv ℝ T (L x)).comp (fderiv ℝ L x))
    have hi : Injective D := (encode_injective s hs).comp ((twist_injective M.scale hu ht _).comp (lift_injective side hk))
    have volume : D.toLinearMap.det=1 := by
      change ((fderiv ℝ f (T (L x))).toLinearMap.comp
        ((fderiv ℝ T (L x)).toLinearMap.comp (fderiv ℝ L x).toLinearMap)).det=1
      rw [LinearMap.det_comp,LinearMap.det_comp,encode_det s hs,twist_det M.scale.ha hu ht,lift_det side hk]
      norm_num
    refine ⟨s,f (T (L x)),asEquiv D hi,volume,(encode_pullbacks s hs).1.trans hr,fun e v w => ?_⟩
    change capField _ _ _ _ _ _ _ _=_
    rw [capField,if_neg hk,pullPair,markedCone]
    exact (encode_form M.scale (star M.rotation*e*M.rotation) b s hs _ _).symm

theorem cap_transport (M : Marking) (b : Tip) (side : Bool) (x : C2) :
    ∃ (t : Bool) (y : C2) (A : C2 ≃L[ℝ] C2), radiusSq y=radiusSq x ∧ ∀ e v w,
      M.field e (.cap b side) x v w =
        dOne (referenceOne M.scale (.cap b t) (star M.rotation*e*M.rotation)) y ![A v,A w] := by
  obtain ⟨t,y,A,_,hr,h⟩ := M.cap_transport_volume b side x
  exact ⟨t,y,A,hr,h⟩

/-- Four times half the wedge square, in one transported real frame common
to the three forms. The factor four is the affine canonical-form normalization. -/
theorem cap_wedge (M : Marking) (b : Tip) (s : Bool) (x : C2) :
    ∃ A : C2 ≃L[ℝ] C2, ∀ e : ℍ, e.re=0 →
      4*pf (M.field e (.cap b s) x) (A ∘ oriented)=Quaternion.normSq e+
      (capD M.scale.a M.scale.S x-1)*(star M.rotation*e*M.rotation).imI^2 := by
  obtain ⟨t,y,F,hr,h⟩ := M.cap_transport b s x
  refine ⟨F.symm,fun e he => ?_⟩
  have hp : pf (M.field e (.cap b s) x) (F.symm ∘ oriented)=
      pf (fun v w => dOne (referenceOne M.scale (.cap b t) (star M.rotation*e*M.rotation)) y ![v,w]) oriented := by
    simp only [pf,h,comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  rw [hp,rotated_pf M.scale b t M.unit he]
  simp only [capD,hr]

theorem definite (M : Marking) (i : ChartIndex) (x : C2) :
    ∃ A : C2 ≃L[ℝ] C2, ∀ e : ℍ, e.re=0 → e≠0 → 0<pf (M.field e i x) (A ∘ oriented) := by
  cases i with
  | window t =>
    refine ⟨ContinuousLinearEquiv.refl ℝ C2,fun e he hn => ?_⟩
    change 0<pf (fun v w => dOne _ x ![v,w]) oriented
    rw [window_pf]
    have h : 0<Quaternion.normSq e := lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hn).symm
    simpa only [Quaternion.normSq_def',he,zero_pow (by decide : 2≠0),zero_add] using h
  | cap b s =>
    obtain ⟨t,y,F,hr,h⟩ := M.cap_transport b s x
    refine ⟨F.symm,fun e he hn => ?_⟩
    have hunit : M.rotation≠0 := by intro h0; simpa [h0] using M.unit
    have hnon := mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hunit) hn) hunit
    have hpos := cap_pf_pos M.scale b t (pure_conjugate M.rotation he) hnon y
    simpa only [pf,h,comp_apply,ContinuousLinearEquiv.apply_symm_apply] using hpos

end Marking
end Ricci5.Kummer.Forms
