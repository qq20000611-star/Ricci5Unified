import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Ricci5.KummerResolution
import Mathlib.MeasureTheory.Measure.WithDensity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Half-period homeomorphisms on the compact replacement and actual
invariant measures. The freely chosen value of the measurable lift on each
exceptional fibre disappears for an atomless torus measure. -/
noncomputable section
open Set Function MeasureTheory
namespace Ricci5.Kummer

def resolvedShift (b : Tip) (y : Resolved) : Resolved :=
  ⟨(translate b (blowdown y),fun c => direction (b+c) y),by
    intro c
    simp only [weight_translate,denominator_translate,numerator_translate]
    exact y.property (b+c)⟩

@[simp] theorem blowdown_shift (b : Tip) (y : Resolved) :
    blowdown (resolvedShift b y)=translate b (blowdown y) := rfl
@[simp] theorem direction_shift (b c : Tip) (y : Resolved) :
    direction c (resolvedShift b y)=direction (b+c) y := rfl

theorem resolvedShift_add (b c : Tip) (y : Resolved) :
    resolvedShift (b+c) y=resolvedShift b (resolvedShift c y) := by
  apply Subtype.ext
  apply Prod.ext (translate_add b c _)
  funext k
  change direction ((b+c)+k) y=direction (c+(b+k)) y
  rw [add_comm b c,add_assoc]
theorem resolvedShift_zero (y : Resolved) : resolvedShift 0 y=y := by
  apply Subtype.ext
  apply Prod.ext (translate_zero _)
  funext k
  exact congrArg (fun j => direction j y) (zero_add k)
theorem resolvedShift_involutive (b : Tip) : Involutive (resolvedShift b) := fun y => by
  rw [← resolvedShift_add,tip_double,resolvedShift_zero]

@[fun_prop] theorem continuous_resolvedShift (b : Tip) : Continuous (resolvedShift b) :=
  (((continuous_translate b).comp continuous_blowdown).prodMk (continuous_pi (fun k =>
    continuous_direction (b+k)))).subtype_mk _

@[fun_prop] theorem measurable_resolvedShift (b : Tip) : Measurable (resolvedShift b) :=
  (((measurable_translate b).comp measurable_blowdown).prodMk (Measurable.of_eval (fun k =>
    measurable_direction (b+k)))).subtype_mk

def resolvedTranslation (b : Tip) : Resolved ≃ₜ Resolved where
  toFun := resolvedShift b
  invFun := resolvedShift b
  left_inv := resolvedShift_involutive b
  right_inv := resolvedShift_involutive b
  continuous_toFun := continuous_resolvedShift b
  continuous_invFun := continuous_resolvedShift b

def measurableTranslation (b : Tip) : Resolved ≃ᵐ Resolved where
  toEquiv := (resolvedTranslation b).toEquiv
  measurable_toFun := measurable_resolvedShift b
  measurable_invFun := measurable_resolvedShift b

theorem shift_lift (b : Tip) (e : Hopf.Sphere) (p : FlatQuotient) :
    resolvedShift b (lift e p)=lift e (translate b p) := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  funext c
  change selected e (b+c) p=selected e c (translate b p)
  simp only [selected,weight_translate,denominator_translate,numerator_translate]

theorem shift_bolt (b c : Tip) (v : Hopf.Sphere) : resolvedShift b (bolt c v)=bolt (b+c) v := by
  change resolvedShift b (lift v (tipPoint c))=_
  rw [shift_lift,tipPoint,translate_tip]
  rfl

@[fun_prop] theorem measurable_lift (e : Hopf.Sphere) : Measurable (lift e) := by
  apply Measurable.subtype_mk
  apply Measurable.prodMk measurable_id
  apply Measurable.of_eval
  intro b
  exact Measurable.ite (measurableSet_eq_fun (measurable_denominator b) measurable_const) measurable_const
    (((measurable_weight b).div (measurable_denominator b)).smul (measurable_numerator b))

def resolvedMeasure (μ : Measure Torus) : Measure Resolved := (quotientMeasure μ).map (lift Hopf.north)

theorem blowdown_measure (μ : Measure Torus) : MeasurePreserving blowdown (resolvedMeasure μ) (quotientMeasure μ) := by
  refine ⟨measurable_blowdown,?_⟩
  unfold resolvedMeasure
  rw [Measure.map_map measurable_blowdown (measurable_lift _)]
  exact Measure.map_id

theorem shift_preserves (μ : Measure Torus) [μ.IsAddLeftInvariant] (b : Tip) :
    MeasurePreserving (measurableTranslation b) (resolvedMeasure μ) (resolvedMeasure μ) := by
  refine ⟨measurable_resolvedShift b,?_⟩
  change Measure.map (resolvedShift b) ((quotientMeasure μ).map _) = _
  rw [Measure.map_map (measurable_resolvedShift b) (measurable_lift _)]
  have he : resolvedShift b ∘ lift Hopf.north = lift Hopf.north ∘ translate b := funext (shift_lift b _)
  rw [he, ← Measure.map_map (measurable_lift _) (measurable_translate b)]
  exact congrArg (Measure.map (lift Hopf.north)) (quotientTranslate_preserving μ b).map_eq

def resolvedCap (b : Tip) := blowdown ⁻¹' tipBall b
theorem measurable_resolvedCap (b : Tip) : MeasurableSet (resolvedCap b) :=
  (measurableSet_tipBall b).preimage measurable_blowdown
theorem disjoint_resolvedCaps : Pairwise (Disjoint on resolvedCap) := fun _ _ h =>
  (quotient_balls_disjoint h).preimage blowdown

theorem shift_resolvedCap (b c : Tip) :
    measurableTranslation b '' resolvedCap c = resolvedCap (b+c) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    change translate b (blowdown z) ∈ tipBall (b+c)
    rw [← translate_tipBall]
    exact ⟨blowdown z,hz,rfl⟩
  · intro hy
    refine ⟨resolvedShift b y,?_,resolvedShift_involutive b y⟩
    change translate b (blowdown y) ∈ tipBall c
    rw [← shift_index b c, ← translate_tipBall]
    exact ⟨blowdown y,hy,rfl⟩

/-- Every measure invariant under the exhibited lifts gives the orbit used by
the global projection theorem. -/
def capOrbitOfInvariant (μ : Measure Resolved) (h : ∀ b, MeasurePreserving (measurableTranslation b) μ μ) :
    CapOrbit μ where
  prototype := resolvedCap 0
  measurable := measurable_resolvedCap 0
  translate := measurableTranslation
  preserving := h
  disjoint := by simpa only [shift_resolvedCap,add_zero] using disjoint_resolvedCaps

def resolvedCapOrbit (μ : Measure Torus) [μ.IsAddLeftInvariant] : CapOrbit (resolvedMeasure μ) :=
  capOrbitOfInvariant _ (shift_preserves μ)

def standardResolvedCapOrbit : CapOrbit (resolvedMeasure (volume : Measure Torus)) := resolvedCapOrbit volume

/-- A volume correction only needs to be invariant almost everywhere. -/
theorem shift_preserves_density (μ : Measure Torus) [μ.IsAddLeftInvariant] (b : Tip)
    (J : Resolved → ENNReal) (hJ : ∀ᵐ y ∂resolvedMeasure μ, J (resolvedShift b y)=J y) :
    MeasurePreserving (measurableTranslation b) ((resolvedMeasure μ).withDensity J)
      ((resolvedMeasure μ).withDensity J) := by
  refine ⟨measurable_resolvedShift b,?_⟩
  ext s hs
  rw [Measure.map_apply (measurableTranslation b).measurable hs,withDensity_apply _ ((measurableTranslation b).measurable hs),
    withDensity_apply _ hs,← (shift_preserves μ b).setLIntegral_comp_preimage_emb
      (measurableTranslation b).measurableEmbedding J s]
  exact lintegral_congr_ae (ae_restrict_of_ae (hJ.mono fun _ h => h.symm))

def densityCapOrbit (μ : Measure Torus) [μ.IsAddLeftInvariant] (J : Resolved → ENNReal)
    (hJ : ∀ b, ∀ᵐ y ∂resolvedMeasure μ, J (resolvedShift b y)=J y) :
    CapOrbit ((resolvedMeasure μ).withDensity J) := capOrbitOfInvariant _ (fun b => shift_preserves_density μ b J (hJ b))

theorem exceptional_null (μ : Measure Torus) [NullSingletonClass μ] (b : Tip) :
    resolvedMeasure μ (blowdown ⁻¹' {tipPoint b}) = 0 := by
  have single : quotientPoint ⁻¹' {tipPoint b} = {halfPeriod b} := by
    ext x
    constructor
    · intro hx
      rcases (Quotient.exact hx : signSetoid.r x (halfPeriod b)) with he|he
      · exact he
      · exact he.trans (neg_halfPeriod b)
    · intro hx
      exact congrArg quotientPoint hx
  have hm : MeasurableSet ({tipPoint b} : Set FlatQuotient) :=
    measurableSet_quotient.mpr (by change MeasurableSet (quotientPoint ⁻¹' {tipPoint b}); rw [single]; measurability)
  rw [(blowdown_measure μ).measure_preimage hm.nullMeasurableSet, quotientMeasure,
    Measure.map_apply measurable_quotientPoint hm,single,measure_singleton]

end Ricci5.Kummer
