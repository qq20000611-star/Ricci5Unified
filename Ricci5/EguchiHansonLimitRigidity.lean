import Ricci5.EguchiHansonTwoChartLimit
import Ricci5.EguchiHansonHodgeKernel

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Connect a two-chart limit in the affine ds, dk coefficients to the
Bochner theorem in the orthogonal coframe. Uniform negative-weight bounds
pass to the limit pointwise; smoothness of the limit is a separate hypothesis. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.HodgeOverlap
open CanonicalForm Wirtinger HodgeAffine EHMaximum

def toCoframe (p w : C2) : C2 :=
  let b := w.2/(CapMetric.weight p.1:ℂ)
  (w.1-b*CapMetric.coefficient p,b)

theorem coframe_eval (p w v : C2) : covalue p (toCoframe p w) v=covPair w v := by
  have hn := Complex.ofReal_ne_zero.mpr (CapMetric.weight_pos p.1).ne'
  simp only [covalue,toCoframe,covPair,CapMetric.vertical]
  field_simp [hn]
  ring

theorem coframe_smooth {w : C2 → C2} (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => toCoframe p (w p)) := by
  have h₀ := contDiff_fst.comp hw
  have h₁ := contDiff_snd.comp hw
  have hweight : ContDiff ℝ (⊤ : ℕ∞) (fun p : C2 => (CapMetric.weight p.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (CapMetric.weight_smooth.comp contDiff_fst)
  have hb := h₁.mul (hweight.inv (fun p => Complex.ofReal_ne_zero.mpr (CapMetric.weight_pos p.1).ne'))
  have hc : ContDiff ℝ (⊤ : ℕ∞) CapMetric.coefficient :=
    (contDiff_const.mul contDiff_snd).mul (Complex.conjCLE.contDiff.comp contDiff_fst)
  have cb : ContDiff ℝ (⊤:ℕ∞) (fun p : C2 => (w p).2 * (CapMetric.weight p.1:ℂ)⁻¹) := by
    simpa only [Function.comp_def,Pi.inv_def,Pi.mul_def] using hb
  have cc : ContDiff ℝ (⊤:ℕ∞) (fun p : C2 => ((w p).2 * (CapMetric.weight p.1:ℂ)⁻¹)*CapMetric.coefficient p) := by fun_prop (disch := assumption)
  have cs : ContDiff ℝ (⊤:ℕ∞) (fun p : C2 => (w p).1) := h₀
  simpa only [toCoframe,div_eq_mul_inv,Pi.sub_def,Pi.mul_def,Function.comp_def] using (cs.sub cc).prodMk cb

private theorem tangent_twice {p : C2} (hp : p.1≠0) (v : C2) :
    (transition (affineChange p)).tangent ((transition p).tangent v)=v := by
  simp only [Frame.tangent_apply,transition,affineChange]
  apply Prod.ext <;> dsimp only <;> field_simp [hp]
  ring

theorem coframe_agree {w : Bool → C2 → C2} (hw : Agree w) :
    CovectorsAgree (fun i p => toCoframe p (w i p)) := by
  intro i p hp v
  rw [coframe_eval,coframe_eval,←tangent_eq hp]
  cases i
  · change covPair (w true (affineChange p)) _=_
    rw [hw _ (inv_ne_zero hp),pull,Frame.pair,tangent_twice hp,affineChange_twice hp]
  · change covPair (w false (affineChange p)) _=covPair (w true p) v
    rw [hw p hp,pull,Frame.pair]

def affineDualSquare (a : ℝ) (p w : C2) := dualSquare a p (toCoframe p w)

theorem weight_passes_to_limit {u : ℕ → Bool → C2 → C2} {w : Bool → C2 → C2}
    (hv : ∀ i p, Tendsto (fun n => u n i p) atTop (𝓝 (w i p))) {a δ C R : ℝ}
    (h : ∀ i p, R≤CapMetric.fibreSquare p → ∀ᶠ n in atTop,
      affineDualSquare a p (u n i p)≤C*(1+CapMetric.fibreSquare p)^(δ/2)) :
    ∀ i p, R≤CapMetric.fibreSquare p → affineDualSquare a p (w i p)≤C*(1+CapMetric.fibreSquare p)^(δ/2) := by
  intro i p hp
  have cont : Continuous (affineDualSquare a p) := by
    unfold affineDualSquare dualSquare toCoframe
    fun_prop
  exact le_of_tendsto (cont.continuousAt.tendsto.comp (hv i p)) (h i p hp)

/-- The earlier smooth negative-weight kernel theorem applies to the very
same affine residual and transition that occur in two-chart extraction. -/
theorem smooth_weighted_zero {a δ : ℝ} (ha : 0<a) (hδ : δ<0) {w : Bool → C2 → C2}
    (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (w i)) (hw : Agree w)
    (hr : ∀ i p, residual a ha (w i) p=0)
    (hg : ∃ C R : ℝ, ∀ i p, R≤CapMetric.fibreSquare p →
      affineDualSquare a p (w i p)≤C*(1+CapMetric.fibreSquare p)^(δ/2)) : ∀ i p, w i p=0 := by
  let u (i : Bool) (p : C2) := toCoframe p (w i p)
  have hu (i : Bool) : ContDiff ℝ (⊤ : ℕ∞) (u i) := coframe_smooth (hs i)
  have raw (i : Bool) : ChartCompactness.coordinates (affineCoeffs (u i) (hu i))=w i := by
    funext p
    have he (v : C2) := (evaluate_affine (u i) (hu i) p v).trans (coframe_eval p (w i p) v)
    apply Prod.ext
    · simpa [ChartCompactness.coordinates,evaluate,covPair] using he (1,0)
    · simpa [ChartCompactness.coordinates,evaluate,covPair] using he (0,1)
  have hB (i : Bool) (p : C2) : 0≤lap a (fun y => dualSquare a y (u i y)) p := by
    let v := affineCoeffs (u i) (hu i)
    have eqs (z : C2) : ((curl v).val z,(Wirtinger.gauge (inverse a ha) v).val z)=(0:C2) := by
      rw [← ChartCompactness.hodgeRows_smooth (inverse a ha) v z]
      change ChartCompactness.hodgeRows _ (fderiv ℝ (ChartCompactness.coordinates (affineCoeffs (u i) (hu i))) z)=0
      rw [raw]
      exact hr i z
    exact chart_bochner ha (u i) (hu i)
      (Wirtinger.ext fun z => congrArg Prod.fst (eqs z))
      (Wirtinger.ext fun z => congrArg Prod.snd (eqs z)) p
  have vanish := oneForm_zero_of_bochner ha hδ
    (fun i => (hu i).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))) (coframe_agree hw) hB hg
  intro i p
  have he (v : C2) : covPair (w i p) v=0 := by
    rw [← coframe_eval]
    change covalue p (u i p) v=0
    rw [vanish i p]
    simp [covalue]
  exact Prod.ext (by simpa [covPair] using he (1,0)) (by simpa [covPair] using he (0,1))

end Ricci5.Kummer.HodgeOverlap
