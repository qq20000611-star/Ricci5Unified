import Ricci5.KummerOrbitAxisNormal

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instFixedCapTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def fixedCone (m : Marking) (P : BackgroundScale) (e : ℍ) :=
  pullPair (twist m.scale.a (star m.rotation)) (cone P e)

def fixedCap (m : Marking) (P : BackgroundScale) (b : Tip) (s : Bool) (e : ℍ) : PairField C2 :=
  fun x => if x.2 = 0 then fun u v => dOne (referenceOne P (.cap b s) e) x ![u,v]
    else pullPair (capLift s x.2) (fixedCone m P e) x

theorem fixedCap_inner (m : Marking) (P : BackgroundScale) (b : Tip) (s : Bool) (e : ℍ)
    {x : C2} (hx : radiusSq x < m.scale.a^2) (v w : C2) :
    fixedCap m P b s e x v w = dOne (referenceOne P (.cap b s) e) x ![v,w] := by
  by_cases h : x.2 = 0
  · simp [fixedCap,h]
  have r := twist_inner_germ m.scale.ha (star m.rotation)
    (show flatNorm (capLift s x.2 x) < m.scale.a^2 by rwa [lift_norm s h h])
  simp only [fixedCap,ite_eq_right h,fixedCone,pullPair,r.self_of_nhds,
    r.fderiv_eq (𝕜:=ℝ),fderiv_id,id_eq,ContinuousLinearMap.id_apply]
  exact lift_form P e b s h v w

open private flatPair_neg from Ricci5.KummerMarkedCapForms
theorem fixedCone_sign (m : Marking) (P : BackgroundScale) (e : ℍ) (x v w : C2) :
    fixedCone m P e (-x) (-v) (-w) = fixedCone m P e x v w := by
  let f := twist m.scale.a (star m.rotation)
  have hq := m.unit
  have hr := m.band
  have ho (y : C2) : f (-y) = -f y := by simp [f,twist,turn_odd]
  have hf : Differentiable ℝ f :=
    (twist_smooth m.scale.ha ((Quaternion.normSq_star m.rotation).trans hq) (by simpa using hr)).differentiable (by norm_num)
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
  have hs (y u v : C2) : cone P (e) (-y) (-u) (-v)=cone P (e) y u v := by
    rw [cone,cone,hA,smul_neg,show -u - -(Complex.I • v)= -(u-Complex.I • v) from by abel,
      show -u + -(Complex.I • v)= -(u+Complex.I • v) from by abel,hE,hE]
  exact hs _ _ _

theorem fixedCap_branch (m : Marking) (P : BackgroundScale) (b : Tip) (s : Bool)
    (e : ℍ) {p : C2} (hp : p.2≠0) {k : ℂ} (hk : k≠0)
    (hc : ContinuousAt (fun y : C2 => localRoot k y.2) p) :
    fixedCap m P b s e p=pullPair (capLift s k) (fixedCone m P e) p := by
  rw [fixedCap,ite_eq_right hp]
  apply sign_pull (fixedCone_sign m P e)
  let f := fun y : C2 => localRoot p.2 y.2
  let g := fun y : C2 => localRoot k y.2
  have hf : ContinuousAt f p := (localRoot_analytic hp).continuousAt.comp continuous_snd.continuousAt
  have hn : g p≠0 := by intro h; have hsq := localRoot_sq hk hp; change (g p)^2=p.2 at hsq; exact hp (by simpa [h] using hsq.symm)
  have hsq : ∀ᶠ y in 𝓝 p, (f y)^2=(g y)^2 := (continuous_snd.continuousAt.eventually_ne hp).mono
    fun y hy => (localRoot_sq hp hy).trans (localRoot_sq hk hy).symm
  rcases roots_germ hf hc hn hsq with h|h
  · left; exact h.mono fun y hy => congrArg (flatPair s y.1) hy
  · right; exact h.mono fun y hy => (congrArg (flatPair s y.1) hy).trans (flatPair_neg s y.1 (g y))



theorem fixedCap_transport (m : Marking) (b : Tip) (s : Bool) (x : C2) :
    ∃ (i : Bool) (f : C2 → C2), (fderiv ℝ f x).toLinearMap.det = 1 ∧
      radiusSq (f x) = radiusSq x ∧
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ ∀ P e v w, fixedCap m P b s e y v w =
        dOne (referenceOne P (.cap b i) e) (f y) ![fderiv ℝ f y v,fderiv ℝ f y w] := by
  by_cases hk : x.2 = 0
  · refine ⟨s,id,by rw [fderiv_id];exact LinearMap.det_id,rfl,?_⟩
    have h : radiusSq x < m.scale.a^2 := by simpa [radiusSq,hk] using sq_pos_of_pos m.scale.ha
    filter_upwards [radiusSq_continuous.continuousAt.eventually_lt continuousAt_const h] with y hy
    refine ⟨contDiffAt_id,?_⟩
    intro P e v w
    rw [fderiv_id]
    exact fixedCap_inner m P b s e hy v w
  let L := capLift s x.2
  let T := twist m.scale.a (star m.rotation)
  have hu := (Quaternion.normSq_star m.rotation).trans m.unit
  have ht : -(1/2:ℝ) ≤ (star m.rotation).re := by simpa using m.band
  have hr : flatNorm (T (L x)) = radiusSq x :=
    (twist_norm _ hu ht _).trans (lift_norm s hk hk)
  obtain ⟨i,hi⟩ : ∃ i, lead i (T (L x)) ≠ 0 := by
    by_contra! h
    have ha : (T (L x)).1=0 := h false
    have hb : (T (L x)).2=0 := h true
    have hpos := hr.symm ▸ radiusSq_pos hk
    simp [flatNorm,ha,hb] at hpos
  have sl := capLift_analytic s hk
  have st : ContDiff ℝ ∞ T := twist_smooth m.scale.ha hu ht
  have c : ContinuousAt (T ∘ L) x := st.continuous.continuousAt.comp sl.continuousAt
  have nn : ∀ᶠ y in 𝓝 x, lead i (T (L y)) ≠ 0 := by
    have ct : Continuous (lead i) := by cases i; exact continuous_fst; exact continuous_snd
    exact (ct.continuousAt.comp c).eventually_ne hi
  let f := encodeFlat i ∘ (T ∘ L)
  have df (y : C2) (hy : lead i (T (L y)) ≠ 0) (sy : ContDiffAt ℝ ∞ L y) :
      fderiv ℝ f y = (fderiv ℝ (encodeFlat i) (T (L y))).comp
        ((fderiv ℝ T (L y)).comp (fderiv ℝ L y)) := by
    have d := st.differentiable (by simp) (L y)
    have u := sy.differentiableAt (by simp)
    exact (((encode_analytic i hy).restrict_scalars ℝ).differentiableAt (by simp)).hasFDerivAt.comp y
      (d.hasFDerivAt.comp y u.hasFDerivAt) |>.fderiv
  refine ⟨i,f,?_,(encode_pullbacks i hi).1.trans hr,?_⟩
  · rw [df x hi ((sl.restrict_scalars ℝ).of_le le_top)]
    change ((fderiv ℝ (encodeFlat i) (T (L x))).toLinearMap.comp
      ((fderiv ℝ T (L x)).toLinearMap.comp (fderiv ℝ L x).toLinearMap)).det=1
    rw [LinearMap.det_comp,LinearMap.det_comp,encode_det i hi,twist_det m.scale.ha hu ht,lift_det s hk]
    norm_num
  have hz := (localRoot_analytic hk).comp x (contDiffAt_snd (𝕜:=ℂ) (n:=⊤))
  filter_upwards [continuous_snd.continuousAt.eventually_ne hk,hz.eventually (by decide),
    sl.eventually (by decide),nn] with y hy hc hl hn
  have sy : ContDiffAt ℝ ∞ L y := (hl.restrict_scalars ℝ).of_le le_top
  refine ⟨(((encode_analytic i hn).restrict_scalars ℝ).of_le le_top).comp y
    (st.contDiffAt.comp y sy),?_⟩
  intro P e v w
  rw [fixedCap_branch m P b s e hy hk hc.continuousAt,df y hn sy]
  exact (encode_form P e b i hn _ _).symm

end Ricci5.Kummer.Forms.IndependentMarking
