import Ricci5.KummerReferenceTriple
import Ricci5.KummerLocalPrimitives

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The closed reference triple on the punctured flat cover. Nonlinear changes
of real coordinates can now be used on the end; in either resolution chart
its pullback is the same form. -/
noncomputable section
open Set Filter Function Topology
open scoped Quaternion
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame Radial

def coneEnergy (P : BackgroundScale) (x v : C2) := flatEnergy
  (momentum P.a P.S (flatNorm x)) (density P.a P.S (flatNorm x)) x v

def cone (P : BackgroundScale) (e : ℍ) (x v w : C2) :=
  e.imI*((coneEnergy P x (v-Complex.I • w)-coneEnergy P x (v+Complex.I • w))/4) +
    e.imJ*(area v w).re+e.imK*(area v w).im

theorem encode_energy (P : BackgroundScale) (s : Bool) {x : C2} (hx : lead s x≠0) (v : C2) :
    backgroundEnergy P.a P.S (encodeFlat s x) (fderiv ℂ (encodeFlat s) x v)=coneEnergy P x v := by
  let f := unsquareFlat s
  have hl : ContDiffAt ℂ ⊤ (lead s) x := by cases s; exact contDiffAt_fst; exact contDiffAt_snd
  have ho : ContDiffAt ℂ ⊤ (other s) x := by cases s; exact contDiffAt_snd; exact contDiffAt_fst
  have hf : DifferentiableAt ℂ f x := ((ho.div hl hx).prodMk hl).differentiableAt (by simp)
  have hh : coverFlat s ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [(hl.continuousAt.eventually_ne hx)] with u hu
    cases s <;> simp_all [f,unsquareFlat,coverFlat,lead,other,northFlat,southFlat,comp_apply]
  have hx' : coverFlat s (f x)=x := hh.self_of_nhds
  have hu : fderiv ℂ (coverFlat s) (f x) (fderiv ℂ f x v)=v := by
    have hd := hh.fderiv_eq (𝕜:=ℂ)
    rw [fderiv_comp x ((coverFlat_analytic s).differentiable (by simp) _) hf,fderiv_id] at hd
    exact congrArg (fun l : C2 →L[ℂ] C2 => l v) hd
  have hsq : ContDiff ℂ ⊤ squareCover := contDiff_fst.prodMk (contDiff_snd.pow 2)
  have he : encodeFlat s = squareCover ∘ f := rfl
  have hr := (encode_pullbacks s hx).1
  have hn : 0<flatNorm x := by
    rw [←hx',flatNorm_cover]; exact mul_pos (Complex.normSq_pos.mpr hx) (weight_pos _)
  unfold backgroundEnergy capQ capD coneEnergy
  rw [hr,he,fderiv_comp x (hsq.differentiable (by simp) _) hf]
  change energy _ _ (squareCover (f x)) (fderiv ℂ squareCover (f x) (fderiv ℂ f x v)) = _
  rw [←energy_on_cover s (momentum_pos P.a P.S hn).ne' _ hx,hx',hu]

private theorem im_polarization (H : HermitianCoframe) (u v : C2) :
    (H.pair u v).im=(H.square (u-Complex.I • v)-H.square (u+Complex.I • v))/4 := by
  have h := congrArg Complex.im (H.polarization u v)
  simp [Complex.mul_im] at h
  linarith only [h]

theorem encode_form (P : BackgroundScale) (e : ℍ) (b : Tip) (s : Bool) {x : C2}
    (hx : lead s x≠0) (v w : C2) :
    dOne (referenceOne P (.cap b s) e) (encodeFlat s x)
      ![fderiv ℝ (encodeFlat s) x v,fderiv ℝ (encodeFlat s) x w]=cone P e x v w := by
  have hC := (encode_analytic s hx).differentiableAt (by simp)
  let D := fderiv ℂ (encodeFlat s) x
  have he (u : C2) : fderiv ℝ (encodeFlat s) x u=D u := by rw [hC.fderiv_restrictScalars ℝ]; rfl
  rw [he,he,reference_value,im_polarization,cone]
  simp only [chartFrame_square]
  change e.imI*((backgroundEnergy _ _ _ (D v-Complex.I • D w)-
    backgroundEnergy _ _ _ (D v+Complex.I • D w))/4)+e.imJ*(chartForm s (D v) (D w)).re+
    e.imK*(chartForm s (D v) (D w)).im=_
  simp only [←D.map_smul,←D.map_sub,←D.map_add]
  rw [encode_energy P s hx,encode_energy P s hx,(encode_pullbacks s hx).2.1]

/-- At each nonzero point, the same radial tensor has a local smooth primitive
in either flat coordinate whose chosen component does not vanish. -/
theorem cone_local_primitive (P : BackgroundScale) (e : ℍ) (b : Tip) (s : Bool) {x : C2}
    (hx : lead s x≠0) : LocallyExact (cone P e) x := by
  let A := referenceOne P (.cap b s) e
  have hf {z : C2} (hz : lead s z≠0) : ContDiffAt ℝ (⊤ : ℕ∞) (encodeFlat s) z :=
    ((encode_analytic s hz).restrict_scalars ℝ).of_le le_top
  refine ⟨pullOne (encodeFlat s) A,?_⟩
  have hl : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
  filter_upwards [hl.continuousAt.eventually_ne hx] with y hy
  refine ⟨pullOne_smoothAt (hf hy) (referenceOne_smooth P _ e).contDiffAt,?_⟩
  intro v w
  rw [dOne_pull (hf hy) (referenceOne_smooth P _ e).contDiffAt,encode_form P e b s hy]

theorem lift_encode_germ (s : Bool) {k : ℂ} (hk : k≠0) {p : C2} (hp : p.2≠0) :
    encodeFlat s ∘ capLift s k =ᶠ[𝓝 p] id := by
  filter_upwards [continuous_snd.continuousAt.eventually_ne hp] with z hz
  have h := localRoot_sq hk hz
  have hn : localRoot k z.2≠0 := fun e => hz (by simpa [e] using h.symm)
  exact (encode_flatPair s _ _ hn).trans (Prod.ext rfl h)

theorem lift_norm (s : Bool) {k : ℂ} (hk : k≠0) {p : C2} (hp : p.2≠0) :
    flatNorm (capLift s k p)=radiusSq p := by
  have h := localRoot_sq hk hp
  have hn : lead s (capLift s k p)≠0 := by
    rw [capLift,lead_flatPair]; intro he; exact hp (by simpa [he] using h.symm)
  rw [←(encode_pullbacks s hn).1]
  exact congrArg radiusSq (lift_encode_germ s hk hp).self_of_nhds

theorem lift_form (P : BackgroundScale) (e : ℍ) (b : Tip) (s : Bool) {p : C2}
    (hp : p.2≠0) (v w : C2) :
    cone P e (capLift s p.2 p) (fderiv ℝ (capLift s p.2) p v) (fderiv ℝ (capLift s p.2) p w) =
      dOne (referenceOne P (.cap b s) e) p ![v,w] := by
  let f := capLift s p.2
  have hn : lead s (f p)≠0 := by rw [show f p=flatPair s p.1 (localRoot p.2 p.2) from rfl,
    lead_flatPair,localRoot_center hp]; exact root_ne_zero hp
  have hfe := (lift_encode_germ s hp hp).fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp p (((encode_analytic s hn).restrict_scalars ℝ).differentiableAt (by norm_num))
    (((capLift_analytic s hp).restrict_scalars ℝ).differentiableAt (by norm_num)),fderiv_id] at hfe
  have hi (v : C2) : fderiv ℝ (encodeFlat s) (f p) (fderiv ℝ f p v)=v :=
    congrArg (fun l : C2 →L[ℝ] C2 => l v) hfe
  rw [←encode_form P e b s hn,show encodeFlat s (f p)=p from (lift_encode_germ s hp hp).self_of_nhds,hi,hi]

end Ricci5.Kummer.Forms
