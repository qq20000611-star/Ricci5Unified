import Ricci5.KummerOrbitSlopeSystem

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 270000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 130000
local instance instSlopeResidualTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d a : ℝ}
  {Y : Labels → ChartField} {R : Labels → SourceField}


variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}

theorem moving_quotient {f : Labels × C2 → E} {z : Labels × C2} (h : ContDiffAt ℝ 1 f z)
    {w : ι → Labels × C2} (hw : Tendsto w l (𝓝 z)) {t : ι → ℝ} (ht : Tendsto t l (𝓝[≠] 0))
    (p : Labels) :
    Tendsto (fun i => (t i)⁻¹ • (f ((w i).1 + t i • p,(w i).2) - f (w i)))
      l (𝓝 (fderiv ℝ f z (p,0))) := by
  let v : Labels × C2 := (p,0)
  have lim : Tendsto (fun i => w i + t i • v) l (𝓝 z) := by
    simpa using hw.add ((ht.mono_right nhdsWithin_le_nhds).smul_const v)
  have e (i) : (w i + t i • v) = ((w i).1+t i • p,(w i).2) := by apply Prod.ext <;> simp [v]
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let D := ε/(1+‖v‖)
  have dp : 0 < D := by unfold D; positivity
  have a := (h.hasStrictFDerivAt one_ne_zero).isLittleO.bound dp
  filter_upwards [(lim.prodMk_nhds hw).eventually a,ht.eventually self_mem_nhdsWithin] with i hi ni
  have nz : t i ≠ 0 := ni
  change ‖f (w i+t i • v) - f (w i) - fderiv ℝ f z (w i+t i • v-w i)‖ ≤
    D * ‖w i+t i • v-w i‖ at hi
  rw [add_sub_cancel_left,map_smul,norm_smul,e] at hi
  change dist ((t i)⁻¹ • (f ((w i).1+t i • p,(w i).2)-f (w i))) (fderiv ℝ f z v) < ε
  rw [dist_eq_norm,←inv_smul_smul₀ nz (fderiv ℝ f z v),←smul_sub,norm_smul,norm_inv,
    inv_mul_lt_iff₀ (norm_pos_iff.mpr nz)]
  refine hi.trans_lt ?_
  rw [mul_left_comm]
  apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr nz)
  exact (mul_lt_mul_of_pos_left (by linarith : ‖v‖ < 1+‖v‖) dp).trans_eq
    (div_mul_cancel₀ _ (by positivity))

def fieldSlope (Y : Labels → ChartField) (p : Labels) (t : ℝ) (u : Labels) : ChartField :=
  fun b x => t⁻¹ • (Y (u+t • p) b x - Y u b x)

def slopeSource (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple)
    (Y : Labels → ChartField) (p : Labels) (b : ModeSite) (t : ℝ) (z : Labels × C2) :=
  siteSymbol M A T z.1 b z.2 (fieldSlope Y p t z.1 b z.2)

def nextSource (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple)
    (Y : Labels → ChartField) (R : Labels → SourceField) (p : Labels) (u : Labels) : SourceField :=
  fun b x => fderiv ℝ (chartView R b) (u,x) (p,0) -
    fderiv ℝ (chartView (siteSymbol M A T) b) (u,x) (p,0) (Y u b x)

theorem ResponseLaw.moving_source (h : ResponseLaw M A T d Y R)
    {b : ModeSite} (hb : CommonSite M (closedBall 0 d) b)
    (sym : MixedJets (chartView (siteSymbol M A T) b) (d/2))
    {z : Labels × C2} (hz : z ∈ spatialDomain (d/2))
    {w : ι → Labels × C2} (hw : Tendsto w l (𝓝 z)) {t : ι → ℝ} (ht : Tendsto t l (𝓝[≠] 0))
    (p : Labels) :
    Tendsto (fun i => slopeSource M A T Y p b (t i) (w i)) l
      (𝓝 (nextSource M A T Y R p z.1 b z.2)) := by
  have m := (spatialDomain_open _).mem_nhds hz
  have a := moving_quotient ((h.rhs b hb).cOne.contDiffAt m) hw ht p
  have q := moving_quotient (sym.cOne.contDiffAt m) hw ht p
  let y := fun i => ((w i).1+t i • p,(w i).2)
  have ly : Tendsto y l (𝓝 z) := by
    have u := continuous_fst.continuousAt.tendsto.comp hw
    have x := continuous_snd.continuousAt.tendsto.comp hw
    have f : Tendsto (fun i => (w i).1+t i • p) l (𝓝 z.1) := by
      simpa using u.add ((ht.mono_right nhdsWithin_le_nhds).smul_const p)
    exact f.prodMk_nhds x
  have v := ((h.jets b hb).continuous.continuousAt m).tendsto.comp ly
  have app : Continuous (fun z : CoupledRows × ChartTriple => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have prod := app.continuousAt.tendsto.comp (q.prodMk_nhds v)
  apply (a.sub prod).congr'
  filter_upwards [hw.eventually m,ly.eventually m] with i hi hy
  have eq (s : Labels × C2) (hs : s ∈ spatialDomain (d/2)) :
      siteSymbol M A T s.1 b s.2 (Y s.1 b s.2) = R s.1 b s.2 := h.eq _ hb s hs
  have ey := eq _ hy
  simp only [y] at ey
  simp only [chartView,Function.comp_apply,slopeSource,fieldSlope,y,_root_.smul_apply,
    _root_.sub_apply,map_smul,map_sub,eq _ hi,ey,smul_sub]
  abel


theorem uniform_compact_event {X : Type} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {Q : ι → X → Prop} (h : ∀ x ∈ K, ∀ᶠ w in l ×ˢ 𝓝 x, Q w.1 w.2) :
    ∀ᶠ i in l, ∀ x ∈ K, Q i x := by
  have e : ∀ᶠ w in l ×ˢ 𝓝ˢ K, Q w.1 w.2 := by
    rw [hk.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    exact h
  exact e.curry.mono fun _ t => t.self_of_nhdsSet

abbrev stepFilter := 𝓝[≠] (0:ℝ)

theorem ResponseLaw.source_cauchy (h : ResponseLaw M A T d Y R)
    (sym : ∀ b, CommonSite M (closedBall 0 d) b → MixedJets (chartView (siteSymbol M A T) b) (d/2))
    (ha : a < d/2) (c : InnerCover M (closedBall 0 d)) (p : Labels) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m in stepFilter ×ˢ stepFilter, ∀ u ∈ closedBall (0:Labels) a,
      c.sourceBound A T u (fieldSlope Y p m.1 u - fieldSlope Y p m.2 u) ε := by
  have cp := (isCompact_closedBall (0:Labels) a).prod (isCompact_closedBall (0:C2) c.radius)
  have sub : closedBall (0:Labels) a ×ˢ closedBall (0:C2) c.radius ⊆ spatialDomain (d/2) :=
    prod_mono (closedBall_subset_ball ha) (closedBall_subset_ball c.valid.2)
  have all : ∀ᶠ m in stepFilter ×ˢ stepFilter, ∀ b ∈ c.sites,
      ∀ z ∈ closedBall (0:Labels) a ×ˢ closedBall (0:C2) c.radius,
        ‖slopeSource M A T Y p b m.1 z - slopeSource M A T Y p b m.2 z‖ < ε := by
    apply (eventually_all_finset c.sites).mpr
    intro b hb
    apply uniform_compact_event cp
    intro z hz
    let L := (stepFilter ×ˢ stepFilter) ×ˢ 𝓝 z
    have w : Tendsto Prod.snd L (𝓝 z) := tendsto_snd
    have t : Tendsto Prod.fst L (stepFilter ×ˢ stepFilter) := tendsto_fst
    have f := h.moving_source (c.active b hb) (sym b (c.active b hb)) (sub hz) w
      (tendsto_fst.comp t) p
    have g := h.moving_source (c.active b hb) (sym b (c.active b hb)) (sub hz) w
      (tendsto_snd.comp t) p
    exact ((f.sub g).norm.eventually (gt_mem_nhds (by simpa using ep)))
  filter_upwards [all] with m hm
  intro u hu b hb x hx
  simp only [Pi.sub_apply,map_sub]
  exact (hm b hb (u,x) ⟨hu,hx⟩).le

theorem slope_stays {p : Labels} {a A : ℝ} (ha : a < A) :
    ∀ᶠ t in stepFilter, ∀ u ∈ closedBall (0:Labels) a, u+t • p ∈ closedBall (0:Labels) A := by
  have l : Tendsto (fun t : ℝ => t • p) stepFilter (𝓝 0) := by
    simpa using ((tendsto_id.mono_right (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ) (a:=0))).smul_const p)
  filter_upwards [l.eventually (closedBall_mem_nhds _ (sub_pos.mpr ha))] with t ht
  intro u hu
  exact mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (by
    linarith [mem_closedBall_zero_iff.mp hu,mem_closedBall_zero_iff.mp ht]))

end Ricci5.Kummer.Forms.IndependentMarking
