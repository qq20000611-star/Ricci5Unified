import Ricci5.KummerOrbitFixedMode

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
local instance instFixedOverlapTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
open private affine_sheets from Ricci5.KummerMarkedFormTransitions

theorem fixedCap_affine (m : Marking) (P : BackgroundScale) (e : ℍ) (b : Tip) (s : Bool) {p : C2} (hs : p.1≠0) (hk : p.2≠0)
    (v w : C2) : fixedCap m P b (!s) e (affineChange p) (fderiv ℂ affineChange p v)
      (fderiv ℂ affineChange p w) = fixedCap m P b s e p v w := by
  have ht : (affineChange p).2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs) hk
  let g := capLift (!s) (affineChange p).2
  have h := sign_pull (fixedCone_sign m P e) (affine_sheets s hs hk)
  have he := congrFun (congrFun h v) w
  have hF := (affineChange_analytic hs).differentiableAt (by simp)
  have hG := ((capLift_analytic (!s) ht).restrict_scalars ℝ).differentiableAt (by simp)
  dsimp only [pullPair] at he
  rw [fderiv_comp p hG ((affineChange_analytic hs).restrict_scalars ℝ |>.differentiableAt (by simp)),
    hF.fderiv_restrictScalars ℝ] at he
  simp only [fixedCap,ite_eq_right hk,ite_eq_right ht,pullPair,Function.comp_apply,ContinuousLinearMap.comp_apply] at he ⊢
  exact_mod_cast he

theorem fixedCap_agree (M : Marking) (P : BackgroundScale) (e : ℍ) (b c : Tip) (s t : Bool)
    [Nonempty (ChartIndex.cap b s).domain] [Nonempty (ChartIndex.cap c t).domain]
    (p u : affineDomain) (he : chartParam b s p=chartParam c t u) (v w : C2) :
    let i := ChartIndex.cap b s
    let j := ChartIndex.cap c t
    let D := fderiv ℂ (j.chart ∘ i.chart.symm) p.val
    fixedCap M P b t e u.val (D v) (D w)=fixedCap M P b s e p.val v w := by
  dsimp only
  let i := ChartIndex.cap b s
  let j := ChartIndex.cap c t
  have same : i.param p=j.param u := he
  have hx : p.val∈i.chart.target := i.chart_target.symm ▸ p.property
  have hj : i.chart.symm p.val∈j.chart.source := by
    rw [i.chart_symm_param p,same]; exact j.param_mem_source u
  obtain ⟨hbc,_,hg⟩ := cap_chart_formula b c s t hx hj
  subst c
  have hval : ((ChartIndex.cap b t).chart ∘ i.chart.symm) p.val=u.val := by
    rw [Function.comp_apply,i.chart_symm_param p,same]
    exact (ChartIndex.cap b t).chart_param u
  have hv := hg.self_of_nhds.symm.trans hval
  have hrad : radiusSq p.val=radiusSq u.val := by
    rw [←(cap_radius_data b s p).2,he,(cap_radius_data b t u).2]
  by_cases inner : radiusSq p.val<M.scale.a^2
  · have hu : radiusSq u.val<M.scale.a^2 := hrad ▸ inner
    rw [fixedCap_inner M P b t e hu,fixedCap_inner M P b s e inner]
    exact reference_transform P _ (.cap b s) (.cap b t) p u he (mem_univ _) (mem_univ _) v w
  · have hk : p.val.2≠0 := by
      intro h; apply inner; simpa [radiusSq,h] using sq_pos_of_pos M.scale.ha
    have hk' : u.val.2≠0 := by
      intro h; apply inner; rw [hrad]; simpa [radiusSq,h] using sq_pos_of_pos M.scale.ha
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
      exact fixedCap_affine M P e b s h₁ hk v w


theorem fixedMode_rate {m : Marking} {r : ℝ} (h : AxisRange m r)
    (b : Tip) (s : Bool) (x v w : C2) :
    fixedMode m b s r x ![v,w] = (2*Real.pi*r)⁻¹ *
      deriv (fun a => fixedCap m (axisScale m a).scale b s (component 0) x v w) r := by
  obtain ⟨i,f,_,_,eq,_,_⟩ := fixedMode_transport h b s x
  let D := fderiv ℝ f x
  let L := ContinuousAlternatingMap.apply ℝ C2 ℝ ![D v,D w]
  have e : (fun a => fixedCap m (axisScale m a).scale b s (component 0) x v w) =
      fun a => L (axisForm m b i (component 0) (a,f x)) := funext fun a => eq _ _ _ _
  have d := L.hasFDerivAt.comp_hasDerivAt r (scaleRate_deriv (axisForm_reg h b i (component 0) (f x)))
  rw [fixedMode_pull (D:=D) h eq,e,show deriv (fun a => L (axisForm m b i (component 0) (a,f x))) r = _
    from d.deriv]
  change axisMode m b i (r,f x) (D ∘ ![v,w]) = _
  rw [show D ∘ ![v,w] = ![D v,D w] by funext j;fin_cases j <;> rfl]
  rfl

theorem fixedMode_agree {m : Marking} {r : ℝ} (h : AxisRange m r)
    (b : Tip) (s t : Bool) [Nonempty (ChartIndex.cap b s).domain]
    [Nonempty (ChartIndex.cap b t).domain] (p u : affineDomain)
    (he : chartParam b s p = chartParam b t u) (v w : C2) :
    let D := fderiv ℂ ((ChartIndex.cap b t).chart ∘ (ChartIndex.cap b s).chart.symm) p.val
    fixedMode m b t r u.val ![D v,D w] = fixedMode m b s r p.val ![v,w] := by
  intro D
  rw [fixedMode_rate h,fixedMode_rate h]
  exact congrArg (fun f : ℝ → ℝ => (2*Real.pi*r)⁻¹ * deriv f r)
    (funext fun a => fixedCap_agree m (axisScale m a).scale (component 0) b b s t p u he v w)


def fixedTest (m : Marking) (b : Tip) (r : ℝ) : WedgeTest
  | .window _ => 0
  | .cap c s => if c = b then fixedMode m b s r else 0

variable {m : Marking} {r : ℝ}

theorem fixedTest_period (h : AxisRange m r) (b c : Tip) (s : Bool) :
    Integrable (restrictionDensity (fixedTest m b r) c s) ∧
    (∫ z, restrictionDensity (fixedTest m b r) c s z) = if c = b then 1 else 0 := by
  unfold restrictionDensity
  by_cases e : c = b
  · subst c
    simp only [fixedTest,ite_true]
    exact fixedMode_period h b s
  simp [fixedTest,e]

theorem fixedTest_reg (h : AxisRange m r) (b : Tip) (i : ChartIndex) (x : C2) :
    ContDiffAt ℝ ∞ (fixedTest m b r i) x ∧ extDeriv (fixedTest m b r i) x = 0 := by
  have z : ContDiffAt ℝ ∞ (0 : C2 → Two) x ∧ extDeriv (0 : C2 → Two) x = 0 := by
    refine ⟨contDiffAt_const,?_⟩
    simp [extDeriv]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ C2 ℝ (n:=2))
  cases i with
  | window => exact z
  | cap c s =>
    by_cases e : c = b
    · rw [fixedTest,ite_eq_left e]
      exact fixedMode_closed h b s x
    simp only [fixedTest,e,ite_false]
    exact z

theorem fixedTest_exterior (h : AxisRange m r) (b : Tip) (i : ChartIndex) (p : i.domain)
    {S : ℝ} (le : m.scale.S ≤ S) (hy : i.param p ∈ exterior S) :
    fixedTest m b r i p.val = 0 := by
  cases i with
  | window => rfl
  | cap c s =>
    have hy' : chartParam c s p ∈ exterior m.scale.S := fun d hd =>
      hy d ⟨hd.1,hd.2.trans (by gcongr)⟩
    have hx := exterior_cap_flat m.scale.fit c s p hy'
    rw [fixedTest]
    split
    · exact fixedMode_outer h b s hx
    rfl

theorem fixedTest_change (h : AxisRange m r) (b : Tip) {S : ℝ} (le : m.scale.S ≤ S)
    (i j : ChartIndex) [Nonempty i.domain] [Nonempty j.domain] (p : i.domain) (u : j.domain)
    (he : i.param p = j.param u)
    (hi : i.param p ∈ i.active S) (hj : j.param u ∈ j.active S) (v w : C2) :
    let D := fderiv ℂ (j.chart ∘ i.chart.symm) p.val
    fixedTest m b r j u.val ![D v,D w] = fixedTest m b r i p.val ![v,w] := by
  intro D
  by_cases hx : i.param p ∈ exterior S
  · rw [fixedTest_exterior h b i p le hx,fixedTest_exterior h b j u le (he ▸ hx)]
    rfl
  cases i with
  | window => exact (hx hi).elim
  | cap c s =>
    cases j with
    | window => exact (hx (he.symm ▸ hj)).elim
    | cap d t =>
      let i := ChartIndex.cap c s
      let j := ChartIndex.cap d t
      have hp : p.val ∈ i.chart.target := i.chart_target.symm ▸ p.property
      have hu : i.chart.symm p.val ∈ j.chart.source := by
        rw [i.chart_symm_param p,he]; exact j.param_mem_source u
      obtain ⟨hcd,_,_⟩ := cap_chart_formula c d s t hp hu
      subst d
      by_cases e : c = b
      · subst c
        simp only [fixedTest,ite_true]
        exact fixedMode_agree h b s t p u he v w
      simp [fixedTest,e]

theorem fixedTest_probe (h : AxisRange m r) (b : Tip) (M : IndependentMarking)
    (le : m.scale.S ≤ M.atlas.S) : M.ClosedProbe (fixedTest m b r) := by
  refine ⟨⟨fun F => (fixedTest_reg h b F.index F.parameter.val).1,?_⟩,
    fun F => (fixedTest_reg h b F.index F.parameter.val).2⟩
  intro y F G hf hg v w
  dsimp only
  rw [((chart_change_hol F G).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
  exact (@fixedTest_change _ m r h b _ le F.index G.index ⟨F.parameter⟩ ⟨G.parameter⟩
    F.parameter G.parameter (F.at_point.trans G.at_point.symm)
    (F.at_point.symm ▸ hf) (G.at_point.symm ▸ hg) v w).symm

end Ricci5.Kummer.Forms.IndependentMarking
