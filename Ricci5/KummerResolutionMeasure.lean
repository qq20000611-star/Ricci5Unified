import Ricci5.KummerTopologicalAtlas
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.Interval.Set.Infinite

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The exceptional two-spheres have zero lifted four-dimensional measure but
are in its support. Blowdown determines every measure which gives their images
zero mass. Both facts are useful when passing from almost-everywhere to
pointwise statements about continuous tensors. -/
noncomputable section
open Set Function MeasureTheory Topology
namespace Ricci5.Kummer
open Hopf

theorem regular_iff_normal_ne_zero (b : Tip) (side : Bool) (p : affineDomain) :
    blowdown (chartParam b side p) ∈ regular ↔ p.1.2≠0 := by
  have hm := (line_mass side p.1).trans_lt p.property
  obtain ⟨hr,_,hd,_⟩ := core_data b hm
  have hden : denominator b (blowdown (chartParam b side p))=‖p.1.2‖*(1+Complex.normSq p.1.1) :=
    hd.trans (line_mass side p.1)
  constructor
  · intro h hk
    apply (regular_iff _).mp h b
    rw [hden,hk,norm_zero,zero_mul]
  · rintro hk ⟨c,hc⟩
    have hmem := (mem_tipBall_iff b _).mpr (hr.trans_le gate_le_quarter)
    have ht : tipPoint c∈tipBall c := (mem_tipBall_iff c _).mpr (by rw [radius_tip]; norm_num)
    by_cases hcb : c=b
    · subst c
      have h0 := (denominator_zero_iff b _).mpr hc.symm
      rw [hden] at h0
      exact (mul_ne_zero (norm_ne_zero_iff.mpr hk) (by linarith [Complex.normSq_nonneg p.1.1])) h0
    · exact disjoint_left.mp (quotient_balls_disjoint hcb) ht
        (show tipPoint c∈tipBall b from hc.symm ▸ hmem)

theorem regular_dense : Dense (blowdown ⁻¹' regular) := by
  intro y
  rcases two_kinds_of_charts y with ⟨t,p,rfl⟩|⟨b,s,p,rfl⟩
  · exact subset_closure (window_regular t p)
  · have hd : Dense {q : affineDomain | q.1.2≠0} :=
      (dense_compl_singleton (0:ℂ)).preimage (isOpenMap_snd.comp affineDomain_open.isOpenMap_subtype_val)
    exact map_mem_closure (continuous_chartParam b s) (hd p) (fun q hq => (regular_iff_normal_ne_zero b s q).mpr hq)

instance quotientOpenPositive (μ : Measure Torus) [μ.IsOpenPosMeasure] : (quotientMeasure μ).IsOpenPosMeasure := by
  constructor
  rintro U hU ⟨p,hp⟩
  obtain ⟨t,ht⟩ := Quotient.exists_rep p
  have he : quotientPoint t = p := ht
  have hn : (quotientPoint ⁻¹' U).Nonempty := ⟨t,show quotientPoint t ∈ U by rwa [he]⟩
  exact ((hU.preimage continuous_quotient_mk').measure_pos μ hn).trans_le
    (Measure.le_map_apply measurable_quotientPoint.aemeasurable U) |>.ne'

instance resolvedOpenPositive (μ : Measure Torus) [μ.IsOpenPosMeasure] : (resolvedMeasure μ).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨y,hyU,hyr⟩ := dense_iff_inter_open.mp regular_dense U hU hne
  let W : Set regular := (fun p : regular => lift Hopf.north p) ⁻¹' U
  have hw : IsOpen W := hU.preimage (continuous_regular_lift _)
  have hn : W.Nonempty := by
    refine ⟨⟨blowdown y,hyr⟩,?_⟩
    change lift Hopf.north (blowdown y)∈U
    rwa [lift_regular_inverse y hyr]
  have sub : (Subtype.val '' W : Set FlatQuotient) ⊆ lift Hopf.north ⁻¹' U := by
    rintro _ ⟨p,hp,rfl⟩
    exact hp
  exact (((regular_open.isOpenMap_subtype_val W hw).measure_pos (quotientMeasure μ) (hn.image _)).trans_le
    ((measure_mono sub).trans (Measure.le_map_apply (measurable_lift _).aemeasurable U))).ne'

theorem measurable_tip_singleton (b : Tip) : MeasurableSet ({tipPoint b} : Set FlatQuotient) := by
  have he : {tipPoint b} = (denominator b) ⁻¹' {0} := by
    ext p; exact (denominator_zero_iff b p).symm
  rw [he]; exact (measurable_denominator b) (measurableSet_singleton _)

theorem ae_regular_of_pushforward {μ : Measure Resolved} {ν : Measure FlatQuotient}
    (hm : MeasurePreserving blowdown μ ν) (ht : ∀ b, ν {tipPoint b}=0) :
    ∀ᵐ y ∂μ, blowdown y∈regular := by
  have h (b : Tip) : ∀ᵐ y ∂μ, blowdown y≠tipPoint b := by
    apply ae_iff.mpr
    simp only [not_not]
    change μ (blowdown ⁻¹' {tipPoint b})=0
    rw [hm.measure_preimage (measurable_tip_singleton b).nullMeasurableSet,ht]
  filter_upwards [ae_all_iff.mpr h] with y hy
  exact fun ⟨b,hb⟩ => hy b hb.symm

theorem measure_determined_by_blowdown {μ : Measure Resolved} {ν : Measure FlatQuotient}
    (hm : MeasurePreserving blowdown μ ν) (ht : ∀ b, ν {tipPoint b}=0) (e : Sphere) :
    ν.map (lift e) = μ := by
  have he : lift e ∘ blowdown =ᵐ[μ] id :=
    (ae_regular_of_pushforward hm ht).mono fun y hy => lift_regular_inverse y hy e
  rw [← hm.map_eq, Measure.map_map (measurable_lift _) measurable_blowdown,
    Measure.map_congr he,Measure.map_id]

theorem shift_preserving_of_pushforward {μ : Measure Resolved} {ν : Measure FlatQuotient}
    (hm : MeasurePreserving blowdown μ ν) (ht : ∀ c, ν {tipPoint c}=0) (b : Tip)
    (hb : MeasurePreserving (quotientTranslate b) ν ν) :
    MeasurePreserving (measurableTranslation b) μ μ := by
  have hl := measure_determined_by_blowdown hm ht Hopf.north
  refine ⟨measurable_resolvedShift b,?_⟩
  rw [← hl]
  change Measure.map (resolvedShift b) (ν.map _) = _
  rw [Measure.map_map (measurable_resolvedShift b) (measurable_lift _)]
  have he : resolvedShift b ∘ lift Hopf.north = lift Hopf.north ∘ translate b := funext (shift_lift b _)
  rw [he,←Measure.map_map (measurable_lift _) (measurable_translate b)]
  exact congrArg (Measure.map (lift Hopf.north)) hb.map_eq

theorem torus_volume_noAtoms : NullSingletonClass (volume : Measure Torus) := by
  letI : Infinite (Ioc (0:ℝ) (0+1)) := Set.infinite_coe_iff.mpr (Set.Ioc_infinite (by norm_num))
  letI : Infinite UnitAddCircle := Infinite.of_injective _ (AddCircle.equivIoc (1:ℝ) 0).symm.injective
  letI : Infinite Torus := Infinite.of_injective (fun x : UnitAddCircle => fun _ : Fin 4 => x)
    (fun _ _ h => congrFun h 0)
  constructor
  intro x
  rw [Measure.addHaar_singleton volume x]
  by_contra h
  have inf := (Set.infinite_univ (α:=Torus)).meas_eq_top (μ:=volume)
    ⟨volume ({0} : Set Torus),h,fun y _ => (Measure.addHaar_singleton volume y).ge⟩
  exact (measure_ne_top (volume : Measure Torus) univ) inf

theorem standard_bolt_null (b : Tip) :
    resolvedMeasure (volume : Measure Torus) (blowdown ⁻¹' {tipPoint b})=0 := by
  letI : NullSingletonClass (volume : Measure Torus) := torus_volume_noAtoms
  exact exceptional_null volume b
theorem standard_open_positive {U : Set Resolved} (hu : IsOpen U) (hne : U.Nonempty) :
    0 < resolvedMeasure (volume : Measure Torus) U := hu.measure_pos _ hne
end Ricci5.Kummer
