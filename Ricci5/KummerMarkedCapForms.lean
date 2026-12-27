import Ricci5.KummerMarkedConeForms

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The marked two-forms on the genuine affine charts of the exceptional
curves. Square-root branches are compared as germs, including their
differentials. At the bolt the chart form is the rotated reference form. -/
noncomputable section
open Set Filter Function Topology
open scoped Quaternion
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame

theorem markedCone_sign (P : BackgroundScale) {q : ℍ} (hq : Quaternion.normSq q=1)
    (hr : -(1/2:ℝ)≤q.re) (e : ℍ) (x v w : C2) :
    markedCone P q e (-x) (-v) (-w)=markedCone P q e x v w := by
  let f := twist P.a (star q)
  have ho (y : C2) : f (-y) = -f y := by simp [f,twist,turn_odd]
  have hf : Differentiable ℝ f :=
    (twist_smooth P.ha ((Quaternion.normSq_star q).trans hq) (by simpa using hr)).differentiable (by norm_num)
  have he : f ∘ (fun y : C2 => -y) = -f := funext ho
  have hd := congrArg (fun h : C2 → C2 => fderiv ℝ h x) he
  have hneg : HasFDerivAt (fun y : C2 => -y) (-(ContinuousLinearMap.id ℝ C2)) x := (hasFDerivAt_id x).neg
  change fderiv ℝ (f ∘ fun y : C2 => -y) x = fderiv ℝ (-f) x at hd
  rw [fderiv_comp x (hf _) hneg.differentiableAt,hneg.fderiv,fderiv_neg] at hd
  have hJ (v : C2) : fderiv ℝ f (-x) (-v) = -fderiv ℝ f x v :=
    congrArg (fun D : C2 →L[ℝ] C2 => D v) hd
  have hn (x : C2) : flatNorm (-x)=flatNorm x := by simp [flatNorm]
  have hE (y u : C2) : coneEnergy P (-y) (-u)=coneEnergy P y u := by
    simp [coneEnergy,flatEnergy,hn,area,radialLinear]
  have hA (v w : C2) : area (-v) (-w)=area v w := by simp [area]
  change cone P _ (f (-x)) (fderiv ℝ f (-x) (-v)) (fderiv ℝ f (-x) (-w))=_
  rw [ho,hJ,hJ]
  have hs (y u v : C2) : cone P (star q*e*q) (-y) (-u) (-v)=cone P (star q*e*q) y u v := by
    rw [cone,cone,hA,smul_neg,show -u - -(Complex.I • v)= -(u-Complex.I • v) from by abel,
      show -u + -(Complex.I • v)= -(u+Complex.I • v) from by abel,hE,hE]
  exact hs _ _ _

theorem sign_pull {B : PairField C2} (hB : ∀ x u v, B (-x) (-u) (-v)=B x u v)
    {f g : C2 → C2} {x : C2} (h : f=ᶠ[𝓝 x] g ∨ f=ᶠ[𝓝 x] -g) :
    pullPair f B x=pullPair g B x := by
  rcases h with h|h
  · funext u v
    simp only [pullPair,h.self_of_nhds,h.fderiv_eq (𝕜:=ℝ)]
  · funext u v
    simp only [pullPair,h.self_of_nhds,h.fderiv_eq (𝕜:=ℝ),Pi.neg_apply,fderiv_neg,ContinuousLinearMap.neg_apply,hB]

theorem roots_germ {f g : C2 → ℂ} {x : C2} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hn : g x≠0) (hs : ∀ᶠ y in 𝓝 x, (f y)^2=(g y)^2) :
    f=ᶠ[𝓝 x] g ∨ f=ᶠ[𝓝 x] -g := by
  by_cases he : f x=g x
  · left
    have h₀ : f x≠-g x := by rw [he]; intro h; apply hn; linear_combination h/2
    filter_upwards [hs,((hf.sub hg.neg).eventually_ne (sub_ne_zero.mpr h₀)).mono (fun _ h => sub_ne_zero.mp h)] with y hy hy'
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hy).resolve_right hy'
  · right
    filter_upwards [hs,((hf.sub hg).eventually_ne (sub_ne_zero.mpr he)).mono (fun _ h => sub_ne_zero.mp h)] with y hy hy'
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hy).resolve_left hy'

private theorem flatPair_neg (s : Bool) (u z : ℂ) : flatPair s u (-z) = -flatPair s u z := by
  cases s <;> simp [flatPair]

def capField (P : BackgroundScale) (q e : ℍ) (b : Tip) (side : Bool) : PairField C2 :=
  fun p => if p.2=0 then fun u v => dOne (referenceOne P (.cap b side) (star q*e*q)) p ![u,v]
    else pullPair (capLift side p.2) (markedCone P q e) p

theorem cap_inner (P : BackgroundScale) (q e : ℍ) (b : Tip) (s : Bool) {p : C2}
    (hp : radiusSq p<P.a^2) (u v : C2) : capField P q e b s p u v=
    dOne (referenceOne P (.cap b s) (star q*e*q)) p ![u,v] := by
  by_cases hk : p.2=0
  · simp [capField,hk]
  · rw [capField,if_neg hk,pullPair,markedCone_inner P q e (by rwa [lift_norm s hk hk]),lift_form P _ b s hk]

private theorem cap_branch (P : BackgroundScale) {q : ℍ} (hq : Quaternion.normSq q=1)
    (hr : -(1/2:ℝ)≤q.re) (e : ℍ) (b : Tip) (s : Bool) {p : C2} (hp : p.2≠0) {k : ℂ}
    (hk : k≠0) (hc : ContinuousAt (fun y : C2 => localRoot k y.2) p) :
    capField P q e b s p=pullPair (capLift s k) (markedCone P q e) p := by
  rw [capField,if_neg hp]
  apply sign_pull (markedCone_sign P hq hr e)
  let f := fun y : C2 => localRoot p.2 y.2
  let g := fun y : C2 => localRoot k y.2
  have hf : ContinuousAt f p := (localRoot_analytic hp).continuousAt.comp continuous_snd.continuousAt
  have hn : g p≠0 := by intro h; have hsq := localRoot_sq hk hp; change (g p)^2=p.2 at hsq; exact hp (by simpa [h] using hsq.symm)
  have hsq : ∀ᶠ y in 𝓝 p, (f y)^2=(g y)^2 := (continuous_snd.continuousAt.eventually_ne hp).mono
    fun y hy => (localRoot_sq hp hy).trans (localRoot_sq hk hy).symm
  rcases roots_germ hf hc hn hsq with h|h
  · left; exact h.mono fun y hy => congrArg (flatPair s y.1) hy
  · right; exact h.mono fun y hy => (congrArg (flatPair s y.1) hy).trans (flatPair_neg s y.1 (g y))

theorem cap_locally_exact (P : BackgroundScale) {q : ℍ} (hq : Quaternion.normSq q=1)
    (hr : -(1/2:ℝ)≤q.re) (e : ℍ) (b : Tip) (s : Bool) (p : C2) :
    LocallyExact (capField P q e b s) p := by
  by_cases hk : p.2=0
  · have hR : radiusSq p<P.a^2 := by simpa [radiusSq,hk] using sq_pos_of_pos P.ha
    apply (locallyExact_dOne (referenceOne_smooth P (.cap b s) (star q*e*q)) p).congr
    filter_upwards [radiusSq_continuous.continuousAt.eventually_lt continuousAt_const hR] with y hy
    exact funext fun u => funext fun v => (cap_inner P q e b s hy u v).symm
  · have hf := capLift_analytic s hk
    have hf' : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ (⊤ : ℕ∞) (capLift s p.2) y :=
      (hf.eventually (by decide)).mono fun _ h => (h.restrict_scalars ℝ).of_le le_top
    have hh : 0<flatNorm (capLift s p.2 p) := (lift_norm s hk hk).symm ▸ radiusSq_pos hk
    apply ((markedCone_local_primitive P hq hr e hh).pull hf').congr
    have hz := (localRoot_analytic hk).comp p (contDiffAt_snd (𝕜:=ℂ) (n:=⊤))
    filter_upwards [continuous_snd.continuousAt.eventually_ne hk,hz.eventually (by decide)] with y hy hc
    exact (cap_branch P hq hr e b s hy hk hc.continuousAt).symm

end Ricci5.Kummer.Forms
