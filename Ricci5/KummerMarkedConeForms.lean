import Ricci5.KummerConeTriple
import Ricci5.KummerFramedCollar

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On the punctured double cover we pull back the rotated triple by the
inverse radial marking. On the actual exterior this recovers the fixed
flat two-forms. Every pulled-back two-form has a smooth local primitive. -/
noncomputable section
open Set Filter Function Topology
open scoped Quaternion InnerProductSpace
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame Radial

def quat : C2 ≃L[ℝ] ℍ := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun z => ⟨z.1.re,z.1.im,z.2.re,z.2.im⟩
    invFun := fun x => (⟨x.re,x.imI⟩,⟨x.imJ,x.imK⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; ext <;> simp }

theorem quat_norm (x : C2) : Quaternion.normSq (quat x)=flatNorm x := by
  simp [Quaternion.normSq_def',quat,flatNorm,Complex.normSq_apply]; ring

def rotate (q : ℍ) : C2 →L[ℝ] C2 :=
  quat.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.mul ℝ ℍ q).comp quat.toContinuousLinearMap)

def twist (a : ℝ) (q : ℍ) (x : C2) := quat.symm (turn a q (quat x))

theorem twist_norm (a : ℝ) {q : ℍ} (hq : Quaternion.normSq q=1) (hr : -(1/2:ℝ)≤q.re) (x : C2) :
    flatNorm (twist a q x)=flatNorm x := by
  rw [←quat_norm,twist,quat.apply_symm_apply,turn_radius a hq hr,quat_norm]

theorem twist_smooth {a : ℝ} (ha : 0<a) {q : ℍ} (hq : Quaternion.normSq q=1) (hr : -(1/2:ℝ)≤q.re) :
    ContDiff ℝ (⊤ : ℕ∞) (twist a q) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact quat.symm.contDiff.contDiffAt.comp x
    (turn_smoothAt contDiffAt_const ha contDiffAt_const quat.contDiff.contDiffAt hq hr)

theorem twist_inner_germ {a : ℝ} (ha : 0<a) (q : ℍ) {x : C2} (hx : flatNorm x<a^2) :
    twist a q =ᶠ[𝓝 x] id := by
  have hn : Continuous flatNorm := (normSq_smooth.comp contDiff_fst).continuous.add
    ((normSq_smooth.comp contDiff_snd).continuous)
  filter_upwards [hn.continuousAt.eventually_lt continuousAt_const hx] with y hy
  simp [twist,turn_inner ha q _ ((quat_norm y).trans_le hy.le)]

theorem twist_outer_germ {a : ℝ} (ha : 0<a) {q : ℍ} (hq : Quaternion.normSq q=1)
    {x : C2} (hx : 2*a^2<flatNorm x) : twist a q =ᶠ[𝓝 x] rotate q := by
  have hn : Continuous flatNorm := (normSq_smooth.comp contDiff_fst).continuous.add
    ((normSq_smooth.comp contDiff_snd).continuous)
  filter_upwards [continuousAt_const.eventually_lt hn.continuousAt hx] with y hy
  change quat.symm (turn a q (quat y))=quat.symm (q*quat y)
  rw [turn_outer ha hq _ (hy.le.trans_eq (quat_norm y).symm)]

def euclidean (e : ℍ) (u v : C2) :=
  e.imI*((euclideanFrame.pair u v).im)+e.imJ*(area u v).re+e.imK*(area u v).im

theorem euclidean_quaternion {e : ℍ} (he : e.re=0) (u v : C2) :
    euclidean e u v=flatForm e (quat u) (quat v) := by
  simp [euclidean,euclideanFrame,HermitianCoframe.pair,area,flatForm,quat,Quaternion.inner_def,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,Complex.mul_re,
    Complex.mul_im,he]
  ring

theorem cone_outer (P : BackgroundScale) (e : ℍ) {x : C2} (hx : 2*P.S<flatNorm x) (v w : C2) :
    cone P e x v w=euclidean e v w := by
  obtain ⟨hQ,hD⟩ := outer_model P.a P.hS hx
  have hn : 0<flatNorm x := lt_trans (mul_pos (by norm_num) P.hS) hx
  have hE (u : C2) : coneEnergy P x u=euclideanFrame.square u := by
    rw [coneEnergy,hQ,hD,flatEnergy_euclidean hn]; simp [euclideanFrame,HermitianCoframe.square,flatNorm]
  unfold cone euclidean
  simp_rw [hE]
  rw [show (euclideanFrame.pair v w).im= _ from by
    have h := congrArg Complex.im (euclideanFrame.polarization v w)
    simp [Complex.mul_im] at h
    exact show (euclideanFrame.pair v w).im=(euclideanFrame.square (v-Complex.I • w)-
      euclideanFrame.square (v+Complex.I • w))/4 from by linarith only [h]]

theorem pure_conjugate (q : ℍ) {e : ℍ} (he : e.re=0) : (star q*e*q).re=0 := by
  simp [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,he]; ring

def markedCone (P : BackgroundScale) (q e : ℍ) (x v w : C2) :=
  let f := twist P.a (star q)
  cone P (star q*e*q) (f x) (fderiv ℝ f x v) (fderiv ℝ f x w)

theorem markedCone_inner (P : BackgroundScale) (q e : ℍ) {x : C2} (hx : flatNorm x<P.a^2) (v w : C2) :
    markedCone P q e x v w=cone P (star q*e*q) x v w := by
  have h := twist_inner_germ P.ha (star q) hx
  simp only [markedCone,h.self_of_nhds,h.fderiv_eq (𝕜:=ℝ),fderiv_id,id_eq,ContinuousLinearMap.id_apply]

theorem markedCone_outer (P : BackgroundScale) (hfit : P.a^2≤P.S)
    {q e : ℍ} (hq : Quaternion.normSq q=1) (hr : -(1/2:ℝ)≤q.re) (he : e.re=0)
    {x : C2} (hx : 2*P.S<flatNorm x) (v w : C2) : markedCone P q e x v w=euclidean e v w := by
  have hu := (Quaternion.normSq_star q).trans hq
  have hh := twist_outer_germ P.ha hu (show 2*P.a^2<flatNorm x by linarith)
  have ht : 2*P.S<flatNorm (twist P.a (star q) x) := by rw [twist_norm P.a hu (by simpa using hr)]; exact hx
  rw [markedCone,cone_outer P _ ht,euclidean_quaternion (pure_conjugate q he),euclidean_quaternion he,
    hh.fderiv_eq (𝕜:=ℝ),(rotate (star q)).fderiv]
  change flatForm (star q*e*q) (quat (quat.symm (star q*quat v))) (quat (quat.symm (star q*quat w)))=_
  rw [quat.apply_symm_apply,quat.apply_symm_apply,flatForm_pullback hu,star_star]
  have hc : q*(star q*e*q)*star q=e := by
    simp only [←mul_assoc,Quaternion.self_mul_star,hq]
    simp [mul_assoc,Quaternion.self_mul_star,hq]
  rw [hc]

theorem markedCone_local_primitive (P : BackgroundScale) {q : ℍ}
    (hq : Quaternion.normSq q=1) (hr : -(1/2:ℝ)≤q.re) (e : ℍ) {x : C2} (hx : 0<flatNorm x) :
    LocallyExact (markedCone P q e) x := by
  let f := twist P.a (star q)
  have hu := (Quaternion.normSq_star q).trans hq
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := twist_smooth P.ha hu (by simpa using hr)
  have hn : 0<flatNorm (f x) := by rw [twist_norm P.a hu (by simpa using hr)]; exact hx
  obtain ⟨s,hs⟩ : ∃ s, lead s (f x)≠0 := by
    by_contra! h
    have ha : (f x).1=0 := h false
    have hb : (f x).2=0 := h true
    simp [flatNorm,ha,hb] at hn
  exact (cone_local_primitive P (star q*e*q) 0 s hs).pull (Eventually.of_forall fun _ => hf.contDiffAt)

end Ricci5.Kummer.Forms
