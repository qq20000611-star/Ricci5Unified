import Ricci5.KummerCapTangentFrame
import Ricci5.KummerCapSurfaceFrame

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A smooth, complex-linear trivialization of the actual cap tangent
fibres, including the zero section. -/
noncomputable section
open Set Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.CapFrame
open CanonicalForm CapMetric MovingDisk

def linearFrame (south : Bool) (p : C2) : C2 ≃L[ℂ] C2 := LinearEquiv.toContinuousLinearEquiv
  { chartEquiv south p with
    map_add' v w := by
      change components south p (v+w)=components south p v+components south p w
      cases south <;> apply Prod.ext <;>
        simp [components,applyGauge,raw,vertical,div_eq_mul_inv] <;> ring
    map_smul' c v := by
      change components south p (c • v)=c • components south p v
      cases south <;> apply Prod.ext <;>
        simp [components,applyGauge,raw,vertical,div_eq_mul_inv,smul_eq_mul] <;> ring }

private theorem weight_ne (s : ℂ) : (CapMetric.weight s:ℂ)≠0 := by exact_mod_cast (CapMetric.weight_pos s).ne'

private theorem divC {f g : C2 × C2 → ℂ} (hf : ContDiff ℝ (⊤:ℕ∞) f) (hg : ContDiff ℝ (⊤:ℕ∞) g)
    (hn : ∀ x, g x≠0) : ContDiff ℝ (⊤:ℕ∞) (fun x => f x/g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hn)

theorem frame_smooth (south : Bool) :
    ContDiff ℝ (⊤:ℕ∞) (fun x : C2 × C2 => linearFrame south x.1 x.2) := by
  let s (x : C2 × C2) := x.1.1
  let k (x : C2 × C2) := x.1.2
  let v (x : C2 × C2) := x.2.1
  let w (x : C2 × C2) := x.2.2
  let W (x : C2 × C2) := (CapMetric.weight (s x):ℂ)
  have hs : ContDiff ℝ (⊤:ℕ∞) s := contDiff_fst.comp contDiff_fst
  have hk : ContDiff ℝ (⊤:ℕ∞) k := contDiff_snd.comp contDiff_fst
  have hv : ContDiff ℝ (⊤:ℕ∞) v := contDiff_fst.comp contDiff_snd
  have hw : ContDiff ℝ (⊤:ℕ∞) w := contDiff_snd.comp contDiff_snd
  have hW : ContDiff ℝ (⊤:ℕ∞) W := Complex.ofRealCLM.contDiff.comp (weight_smooth.comp hs)
  have nz (x) : W x≠0 := weight_ne _
  have hb : ContDiff ℝ (⊤:ℕ∞) (fun x => star (s x)) := Complex.conjCLE.contDiff.comp hs
  have hc : ContDiff ℝ (⊤:ℕ∞) (fun x : C2 × C2 => coefficient x.1) := ((contDiff_const.mul hk).mul hb)
  have V : ContDiff ℝ (⊤:ℕ∞) (fun x : C2 × C2 => vertical x.1 x.2) := (hW.mul hw).add (hc.mul hv)
  cases south
  · have h := divC hv.neg hW nz
    exact (divC (((hs.pow 2).mul V).sub h) hW nz).prodMk (divC (V.add ((hb.pow 2).mul h)) hW nz)
  · have h := divC hv hW nz
    exact (divC (V.sub ((hb.pow 2).mul h)) hW nz).prodMk (divC (((hs.pow 2).mul V).add h) hW nz)

theorem inverse_frame_smooth (south : Bool) :
    ContDiff ℝ (⊤:ℕ∞) (fun x : C2 × C2 => (linearFrame south x.1).symm x.2) := by
  let s (x : C2 × C2) := x.1.1
  let k (x : C2 × C2) := x.1.2
  let v (x : C2 × C2) := x.2.1
  let w (x : C2 × C2) := x.2.2
  let W (x : C2 × C2) := (CapMetric.weight (s x):ℂ)
  have hs : ContDiff ℝ (⊤:ℕ∞) s := contDiff_fst.comp contDiff_fst
  have hk : ContDiff ℝ (⊤:ℕ∞) k := contDiff_snd.comp contDiff_fst
  have hv : ContDiff ℝ (⊤:ℕ∞) v := contDiff_fst.comp contDiff_snd
  have hw : ContDiff ℝ (⊤:ℕ∞) w := contDiff_snd.comp contDiff_snd
  have hW : ContDiff ℝ (⊤:ℕ∞) W := Complex.ofRealCLM.contDiff.comp (weight_smooth.comp hs)
  have nz (x) : W x≠0 := weight_ne _
  have hb : ContDiff ℝ (⊤:ℕ∞) (fun x => star (s x)) := Complex.conjCLE.contDiff.comp hs
  have hc : ContDiff ℝ (⊤:ℕ∞) (fun x : C2 × C2 => coefficient x.1) := ((contDiff_const.mul hk).mul hb)
  have d : ContDiff ℝ (⊤:ℕ∞) (fun x => gaugeDet (s x)) :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (normSq_smooth.comp hs)).pow 2)
  have c := divC hW d (fun x => gaugeDet_pos (s x))
  cases south
  · have a := c.mul (((hb.pow 2).mul hv).add hw)
    have b := c.mul (hv.neg.add ((hs.pow 2).mul hw))
    have x := hW.neg.mul b
    exact x.prodMk (divC (a.sub (hc.mul x)) hW nz)
  · have a := c.mul (hv.add ((hb.pow 2).mul hw))
    have b := c.mul ((hs.pow 2).neg.mul hv |>.add hw)
    have x := hW.mul b
    exact x.prodMk (divC (a.sub (hc.mul x)) hW nz)

def fibreFrame (b : Tip) (s : Bool) {y : Resolved} (h : y∈chartSet b s) : SurfaceTangent y ≃L[ℂ] C2 :=
  (chartFrameAt b s h).components.trans (linearFrame s (chartFrameAt b s h).parameter.val)

theorem fibreFrame_agree (b : Tip) (s t : Bool) {y : Resolved}
    (hs : y∈chartSet b s) (ht : y∈chartSet b t) : fibreFrame b s hs=fibreFrame b t ht := by
  by_cases same : s=t
  · subst t; rfl
  · let F := chartFrameAt b s hs
    let G := chartFrameAt b t ht
    letI : Nonempty (ChartIndex.cap b s).domain := ⟨F.parameter⟩
    letI : Nonempty (ChartIndex.cap b t).domain := ⟨G.parameter⟩
    have dom : F.parameter.val∈(ChartIndex.cap b s).chart.target :=
      F.value ▸ F.chart.map_source F.in_source
    have hit : (ChartIndex.cap b s).chart.symm F.parameter.val∈(ChartIndex.cap b t).chart.source := by
      change F.chart.symm F.parameter.val∈G.chart.source
      rw [←F.value,F.chart.left_inv F.in_source]; exact G.in_source
    have germ := (cap_chart_formula b b s t dom hit).2.2
    have val : (G.chart ∘ F.chart.symm) F.parameter.val=G.parameter.val := by
      rw [comp_apply,←F.value,F.chart.left_inv F.in_source,G.value]
    have pval := germ.self_of_nhds.symm.trans val
    have alt : t=(!s) := by cases s <;> cases t <;> simp_all
    have ch : capChange s t=affineChange := by funext z; simp [capChange,same]
    have nz : F.parameter.val.1≠0 := by
      change (coordinates b s y).1≠0
      cases s <;> cases t
      · exact (same rfl).elim
      · exact overlap_slope_ne_zero b hs ht
      · rw [chart_transition b y ht hs]
        exact inv_ne_zero (overlap_slope_ne_zero b ht hs)
      · exact (same rfl).elim
    apply ContinuousLinearEquiv.ext
    funext v
    change components s F.parameter.val (F.components v)=components t G.parameter.val (G.components v)
    rw [F.components_change G]
    change components s F.parameter.val (F.components v)=components t G.parameter.val
      (fderiv ℂ ((ChartIndex.cap b t).chart ∘ (ChartIndex.cap b s).chart.symm) F.parameter.val (F.components v))
    rw [germ.fderiv_eq (𝕜:=ℂ),←pval,ch,alt]
    exact (components_change s nz (F.components v)).symm

end Ricci5.Kummer.CapFrame
