import Ricci5.KummerMarkedCapForms

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Conjugate sheets on the overlap of the two affine charts differ by a
locally constant sign. Both their values and their differentials descend. -/
noncomputable section
open Set Filter Topology Function
open scoped Quaternion
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame

private theorem flatPair_change (s : Bool) {u : ℂ} (hu : u≠0) (z : ℂ) :
    flatPair (!s) u⁻¹ (u*z)=flatPair s u z := by cases s <;> simp [flatPair,inv_mul_cancel_left₀ hu]

private theorem flatPair_change_neg (s : Bool) {u : ℂ} (hu : u≠0) (z : ℂ) :
    flatPair (!s) u⁻¹ (-(u*z))= -flatPair s u z := by
  cases s <;> simp [flatPair,inv_mul_cancel_left₀ hu]

private theorem affine_sheets (s : Bool) {p : C2} (hs : p.1≠0) (hk : p.2≠0) :
    let f := capLift s p.2
    let g := capLift (!s) (affineChange p).2 ∘ affineChange
    g =ᶠ[𝓝 p] f ∨ g =ᶠ[𝓝 p] -f := by
  dsimp only
  have ht : (affineChange p).2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs) hk
  let f := fun z : C2 => z.1*localRoot p.2 z.2
  let g := fun z : C2 => localRoot (affineChange p).2 (affineChange z).2
  have hf : ContinuousAt f p := continuousAt_fst.mul ((localRoot_analytic hk).continuousAt.comp continuousAt_snd)
  have hsecond : ContinuousAt (fun z : C2 => (affineChange z).2) p :=
    (continuousAt_fst.pow 2).mul continuousAt_snd
  have hg : ContinuousAt g p := ContinuousAt.comp (f:=fun z : C2 => (affineChange z).2) (x:=p)
    (localRoot_analytic ht).continuousAt hsecond
  have hn : f p ≠ 0 := by simpa [f,localRoot_center hk] using mul_ne_zero hs (root_ne_zero hk)
  have hab := (continuous_fst.continuousAt.eventually_ne hs).and (continuous_snd.continuousAt.eventually_ne hk)
  have he : ∀ᶠ z in 𝓝 p, (g z)^2=(f z)^2 := by
    filter_upwards [hab] with z hz
    change (localRoot (affineChange p).2 (z.1^2*z.2))^2=(z.1*localRoot p.2 z.2)^2
    rw [localRoot_sq ht (mul_ne_zero (pow_ne_zero 2 hz.1) hz.2),mul_pow,localRoot_sq hk hz.2]
  rcases roots_germ hg hf hn he with h|h
  · left
    filter_upwards [h,hab] with z hz hc
    change flatPair (!s) z.1⁻¹ (g z)=_
    rw [hz]; exact flatPair_change s hc.1 _
  · right
    filter_upwards [h,hab] with z hz hc
    change flatPair (!s) z.1⁻¹ (g z)=_
    rw [hz]; exact flatPair_change_neg s hc.1 _

theorem cap_affine_regular (P : BackgroundScale) {q : ℍ} (hq : Quaternion.normSq q=1)
    (hr : -(1/2:ℝ)≤q.re) (e : ℍ) (b : Tip) (s : Bool) {p : C2} (hs : p.1≠0) (hk : p.2≠0)
    (v w : C2) : capField P q e b (!s) (affineChange p) (fderiv ℂ affineChange p v)
      (fderiv ℂ affineChange p w) = capField P q e b s p v w := by
  have ht : (affineChange p).2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs) hk
  let g := capLift (!s) (affineChange p).2
  have h := sign_pull (markedCone_sign P hq hr e) (affine_sheets s hs hk)
  have he := congrFun (congrFun h v) w
  have hF := (affineChange_analytic hs).differentiableAt (by simp)
  have hG := ((capLift_analytic (!s) ht).restrict_scalars ℝ).differentiableAt (by simp)
  dsimp only [pullPair] at he
  rw [fderiv_comp p hG ((affineChange_analytic hs).restrict_scalars ℝ |>.differentiableAt (by simp)),
    hF.fderiv_restrictScalars ℝ] at he
  simp only [capField,if_neg hk,if_neg ht,pullPair,comp_apply,ContinuousLinearMap.comp_apply] at he ⊢
  exact_mod_cast he

theorem cap_outer_reference (P : BackgroundScale) (hf : P.a^2≤P.S) {q e : ℍ}
    (hq : Quaternion.normSq q=1) (hr : -(1/2:ℝ)≤q.re) (he : e.re=0)
    (b : Tip) (s : Bool) {p : C2} (hp : 2*P.S<radiusSq p) (v w : C2) :
    capField P q e b s p v w=dOne (referenceOne P (.cap b s) e) p ![v,w] := by
  have hk : p.2≠0 := by
    intro h
    have : 0<radiusSq p := (mul_pos (by norm_num) P.hS).trans hp
    simp [radiusSq,h] at this
  have hx : 2*P.S<flatNorm (capLift s p.2 p) := by rwa [lift_norm s hk hk]
  rw [capField,if_neg hk,pullPair,markedCone_outer P hf hq hr he hx,←lift_form P e b s hk,cone_outer P e hx]

theorem reference_transform (P : BackgroundScale) (e : ℍ) (i j : ChartIndex) [Nonempty i.domain]
    [Nonempty j.domain] (p : i.domain) (u : j.domain) (same : i.param p=j.param u)
    (hi : i.param p∈i.active P.S) (hj : j.param u∈j.active P.S) (v w : C2) :
    let D := fderiv ℂ (j.chart ∘ i.chart.symm) p.val
    dOne (referenceOne P j e) u.val ![D v,D w]=dOne (referenceOne P i e) p.val ![v,w] := by
  let D := fderiv ℂ (j.chart ∘ i.chart.symm) p.val
  have hA := atlas_area_compatible i j p u same v w
  have hE (z : C2) : j.background P.a P.S u (D z)=i.background P.a P.S p z :=
    atlas_background_compatible P.a P.hS P.fit i j p u same hi hj z
  have hK (I : ChartIndex) (z v w : C2) : ((chartFrame P.a P.S I z).pair v w).im=
      (I.background P.a P.S z (v-Complex.I • w)-I.background P.a P.S z (v+Complex.I • w))/4 := by
    rw [←fundamental_in_chart,ddc_polarization (P.potential_smooth I),P.potential_realizes_energy,P.potential_realizes_energy]
  simp only [reference_value,hK,hA]
  change e.imI*((j.background _ _ _ (D v-Complex.I • D w)-
    j.background _ _ _ (D v+Complex.I • D w))/4)+_+_ = _
  simp only [←D.map_smul,←D.map_sub,←D.map_add,hE]

end Ricci5.Kummer.Forms
