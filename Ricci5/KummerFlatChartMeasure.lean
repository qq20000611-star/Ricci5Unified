import Ricci5.KummerFlatChartJacobian

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local expression of the blowdown probability measure, including caps. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open Hopf Metric

theorem chart_image_measurable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) {s : Set X} (hs : MeasurableSet s) (ht : s ⊆ e.source) :
    MeasurableSet (e '' s) := by
  have eq : e '' s = (Subtype.val : e.target → Y) '' ((e.target.domRestrict e.symm) ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨_,e.map_source (ht hx)⟩,show e.symm (e x) ∈ s by rwa [e.left_inv (ht hx)],rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,hz,e.right_inv z.property⟩
  rw [eq]
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image'
    (hs.preimage (continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm).measurable)

theorem window_measure (t : Torus) [Nonempty (ChartIndex.window t).domain]
    {s : Set C2} (hs : MeasurableSet s) (ht : s ⊆ (ChartIndex.window t).chart.target) :
    flatMeasure ((ChartIndex.window t).chart.symm '' s) = 2 * windowHaar s := by
  classical
  let i := ChartIndex.window t
  let T := i.chart.symm '' s
  have hm : MeasurableSet T := chart_image_measurable i.chart.symm hs ht
  have hfin : windowHaar s ≠ ⊤ := by
    have sub : s ⊆ windowLinear '' (closedBall 0 shapeBound) := by
      intro p hp
      have h : ‖toBasis (pair p.1 p.2)‖ < regularRadius t := show p ∈ i.domain from i.chart_target ▸ ht hp
      refine ⟨pair p.1 p.2,mem_closedBall_zero_iff.mpr ?_,rfl⟩
      have m := basis_inv_bound (toBasis (pair p.1 p.2))
      rw [ContinuousLinearEquiv.symm_apply_apply] at m
      exact m.trans (mul_le_of_le_one_right shape_pos.le (h.le.trans
        ((min_le_left _ _).trans (by norm_num))))
    exact ((measure_mono sub).trans_lt ((isCompact_closedBall _ _).image windowLinear.continuous).measure_lt_top).ne
  have hi : Integrable (T.indicator (1 : Resolved → ℝ)) flatMeasure :=
    (integrable_const _).indicator hm
  have off (y) (hy : y ∉ range (windowParam t)) : T.indicator (1 : Resolved → ℝ) y = 0 := by
    apply indicator_of_notMem
    rintro ⟨p,hp,rfl⟩
    exact hy (i.source_rep (i.chart.map_target (ht hp)))
  have coord (p : windowDomain t) :
      T.indicator (1 : Resolved → ℝ) (windowParam t p) = s.indicator 1 p.val := by
    have iff : windowParam t p ∈ T ↔ p.val ∈ s := by
      constructor
      · rintro ⟨q,hq,e⟩
        have eq : q = p.val := (i.chart.right_inv (ht hq)).symm.trans
          ((congrArg i.chart e).trans (i.chart_param p))
        exact eq ▸ hq
      · exact fun h => ⟨p.val,h,i.chart_symm_param p⟩
    simp only [indicator,iff,Pi.one_apply]
  have h := flat_window_integral t hi off coord
    (fun p hp => indicator_of_notMem (fun h => hp (show p ∈ i.domain from i.chart_target ▸ ht h)) _)
  rw [integral_indicator_one hm,integral_indicator_one hs] at h
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top (by norm_num) hfin)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  exact h


private theorem chart_measure_on_window (i : ChartIndex) [Nonempty i.domain]
    (t : Torus) {s : Set C2} (hs : MeasurableSet s) (ht : s ⊆ i.chart.target)
    (hw : MapsTo i.chart.symm s (range (windowParam t))) :
    flatMeasure (i.chart.symm '' s) = 2 * ENNReal.ofReal (Complex.normSq i.areaCoefficient) *
      windowHaar s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  let j := ChartIndex.window t
  obtain ⟨p,_⟩ := hw hx
  let : Nonempty j.domain := ⟨p⟩
  have h : MapsTo i.chart.symm s j.chart.source := by
    intro y hy
    obtain ⟨q,hq⟩ := hw hy
    exact hq ▸ j.param_mem_source q
  have sub : i.chart.symm '' s ⊆ j.chart.source := image_subset_iff.mpr h
  have hm := chart_image_measurable j.chart (chart_image_measurable i.chart.symm hs ht) sub
  have h₁ := window_measure t hm (image_subset_iff.mpr (j.chart.mapsTo.mono_left sub))
  have eq : j.chart.symm '' (j.chart '' (i.chart.symm '' s)) = i.chart.symm '' s := by
    rw [image_image]
    exact EqOn.image_eq_self (fun y hy => j.chart.left_inv (sub hy))
  rw [eq,←image_comp,window_change_measure i t hs ht h,←mul_assoc] at h₁
  exact h₁

private theorem regular_window_cover :
    ∃ f : ℕ → Torus, (blowdown ⁻¹' regular) ⊆ ⋃ n, range (windowParam (f n)) := by
  apply (HereditarilyLindelofSpace.isLindelof _).indexed_countable_subcover
    (fun t => range (windowParam t)) (fun t => (windowParam_embedding t).isOpen_range)
  intro y hr
  obtain ⟨t,ht⟩ := Quotient.exists_rep (blowdown y)
  have hrep : quotientPoint t=blowdown y := ht
  have hreg : quotientPoint t∈regular := hrep.symm ▸ (show blowdown y ∈ regular from hr)
  refine mem_iUnion.mpr ⟨t,⟨(0,0),window_origin hreg⟩,?_⟩
  have h0 : baseWindow t (0,0) = blowdown y := by
    have e : wrap (pair 0 0)=0 := by
      rw [show pair 0 0 = 0 by ext j; fin_cases j <;> rfl, wrap_origin_eq]
    change quotientPoint (t+wrap (pair 0 0))=_
    rw [e,add_zero,hrep]
  change lift Hopf.north (baseWindow t (0,0))=y
  rw [h0,lift_regular_inverse _ hr]


theorem flat_regular : ∀ᵐ y ∂flatMeasure, blowdown y ∈ regular := by
  have h (b : Tip) : ∀ᵐ y ∂flatMeasure, blowdown y ≠ tipPoint b := by
    apply ae_iff.mpr
    simp only [not_not]
    exact standard_bolt_null b
  filter_upwards [ae_all_iff.mpr h] with y hy
  exact fun ⟨b,hb⟩ => hy b hb.symm

theorem chart_regular (i : ChartIndex) [Nonempty i.domain] :
    ∀ᵐ x ∂windowHaar, x ∈ i.chart.target → blowdown (i.chart.symm x) ∈ regular := by
  have h : ∀ᵐ x ∂windowHaar, x.2 ≠ 0 := by
    apply ae_iff.mpr
    simp only [not_not]
    exact exceptional_plane_null
  filter_upwards [h] with x hx ht
  let p : i.domain := ⟨x,i.chart_target ▸ ht⟩
  rw [show i.chart.symm x = i.param p from i.chart_symm_param p]
  cases i with
  | window t => exact window_regular t p
  | cap b side => exact (regular_iff_normal_ne_zero b side p).mpr hx

theorem flat_chart_measure (i : ChartIndex) [Nonempty i.domain]
    {s : Set C2} (hs : MeasurableSet s) (ht : s ⊆ i.chart.target) :
    flatMeasure (i.chart.symm '' s) = 2 * ENNReal.ofReal (Complex.normSq i.areaCoefficient) *
      windowHaar s := by
  obtain ⟨f,hf⟩ := regular_window_cover
  let V (n : ℕ) := s ∩ i.chart '' (i.chart.source ∩ range (windowParam (f n)))
  let U := disjointed V
  have mV (n) : MeasurableSet (V n) := hs.inter (chart_image_measurable i.chart
    (i.chart.open_source.inter (windowParam_embedding (f n)).isOpen_range).measurableSet inter_subset_left)
  have mU : ∀ n, MeasurableSet (U n) := MeasurableSet.disjointed mV
  have sub (n) : U n ⊆ s := (disjointed_subset V n).trans inter_subset_left
  have sub' (n) := (sub n).trans ht
  have cover (x) (hx : x ∈ s) (hr : blowdown (i.chart.symm x) ∈ regular) : x ∈ ⋃ n, U n := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hf hr)
    unfold U
    rw [iUnion_disjointed]
    exact mem_iUnion.mpr ⟨n,hx,i.chart.symm x,⟨i.chart.map_target (ht hx),hn⟩,i.chart.right_inv (ht hx)⟩
  have he : windowHaar s = windowHaar (⋃ n, U n) := by
    apply measure_congr
    filter_upwards [chart_regular i] with x hx
    exact propext ⟨fun h => cover x h (hx (ht h)),fun h => iUnion_subset sub h⟩
  have him : flatMeasure (i.chart.symm '' s) = flatMeasure (⋃ n, i.chart.symm '' U n) := by
    rw [←image_iUnion]
    apply measure_congr
    filter_upwards [flat_regular] with y hy
    apply propext
    refine ⟨?_,fun h => image_mono (iUnion_subset sub) h⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x,cover x hx hy,rfl⟩
  have disj : Pairwise (Disjoint on (fun n => i.chart.symm '' U n)) := by
    intro m n h
    apply disjoint_left.mpr
    rintro y ⟨x,hx,rfl⟩ ⟨z,hz,eq⟩
    have e := i.chart.symm.injOn (sub' n hz) (sub' m hx) eq
    exact disjoint_left.mp (disjoint_disjointed V h) hx (e ▸ hz)
  rw [him,he,measure_iUnion disj (fun n => chart_image_measurable _ (mU n) (sub' n)),
    measure_iUnion (disjoint_disjointed V) mU,←ENNReal.tsum_mul_left]
  refine tsum_congr fun n => chart_measure_on_window i (f n) (mU n) (sub' n) ?_
  intro x hx
  obtain ⟨y,⟨hy,hr⟩,rfl⟩ := (disjointed_subset V n hx).2
  rwa [i.chart.left_inv hy]


theorem flat_chart_restrict (i : ChartIndex) [Nonempty i.domain] :
    flatMeasure.restrict i.chart.source =
    (2 * ENNReal.ofReal (Complex.normSq i.areaCoefficient)) •
        (windowHaar.restrict i.chart.target).map i.chart.symm := by
  ext s hs
  rw [Measure.restrict_apply hs,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply_of_aemeasurable (i.chart.continuousOn_symm.aemeasurable
      i.chart.open_target.measurableSet) hs,Measure.restrict_apply' i.chart.open_target.measurableSet]
  have hm := chart_image_measurable i.chart (hs.inter i.chart.open_source.measurableSet) inter_subset_right
  have eq : i.chart '' (s ∩ i.chart.source) = (i.chart.symm ⁻¹' s) ∩ i.chart.target := by
    rw [inter_comm s,i.chart.image_source_inter_eq',inter_comm]
  rw [←eq,←flat_chart_measure i hm (image_subset_iff.mpr (i.chart.mapsTo.mono_left inter_subset_right)),
    image_image]
  have he : EqOn (fun x => i.chart.symm (i.chart x)) id (s ∩ i.chart.source) :=
    fun _ h => i.chart.left_inv h.2
  rw [he.image_eq_self]

theorem flat_chart_integral (i : ChartIndex) [Nonempty i.domain] {F : Resolved → ℝ}
    (hm : Measurable F) (hs : ∀ y, y ∉ i.chart.source → F y = 0) :
    (∫ y, F y ∂flatMeasure) = 2 * Complex.normSq i.areaCoefficient *
      ∫ x in i.chart.target, F (i.chart.symm x) ∂windowHaar := by
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hs,flat_chart_restrict,
    integral_smul_measure,integral_map (i.chart.continuousOn_symm.aemeasurable
      i.chart.open_target.measurableSet) hm.aestronglyMeasurable,ENNReal.toReal_mul,
    ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (Complex.normSq_nonneg _),smul_eq_mul]

end Ricci5.Kummer.Forms.IndependentMarking
