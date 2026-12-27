import Ricci5.KummerLocalCoordinates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Continuous data on the actual four-torus sign quotient. Half-period
translation permutes all local data, including the neighborhoods on which the
Hopf direction has full weight. -/
noncomputable section
open Set Function Metric MeasureTheory
namespace Ricci5.Kummer

def tipPoint (b : Tip) := quotientPoint (halfPeriod b)
theorem tip_double (b : Tip) : b+b=0 := by
  funext i
  exact (show ∀ z : ZMod 2, z+z=0 by decide) (b i)
theorem shift_index (b c : Tip) : b+(b+c)=c := by rw [← add_assoc,tip_double,zero_add]

def descend {V : Type*} (f : Torus → V) (h : ∀ x, f (-x)=f x) : FlatQuotient → V :=
  Quotient.lift f (by
    rintro x y (e|e)
    · rw [e]
    · rw [e,h])

theorem continuous_descend {V : Type*} [TopologicalSpace V] (f : Torus → V) (h) (hc : Continuous f) :
    Continuous (descend f h) := hc.quotient_lift _
theorem measurable_descend {V : Type*} [MeasurableSpace V] (f : Torus → V) (h) (hm : Measurable f) :
    Measurable (descend f h) := measurable_from_quotient.mpr hm

@[fun_prop] theorem continuous_translate (b : Tip) : Continuous (translate b) :=
  (isQuotientMap_quotient_mk').continuous_iff.mpr
    (continuous_quotient_mk'.comp ((continuous_const (y:=halfPeriod b)).add continuous_id : Continuous (fun x : Torus => halfPeriod b+x)))

instance flatQuotientHausdorff : T2Space FlatQuotient := by
  constructor
  intro p q
  induction p using Quotient.inductionOn with
  | _ x =>
    induction q using Quotient.inductionOn with
    | _ y =>
      intro h
      let f : Torus → ℝ := fun t => min (dist t x) (dist t (-x))
      have hn (t) : f (-t)=f t := by
        unfold f
        rw [dist_neg_neg,show dist (-t) x=dist t (-x) by simpa using dist_neg_neg t (-x),min_comm]
      have hc := continuous_descend f hn (by unfold f; fun_prop)
      have hx : descend f hn (quotientPoint x)=0 := by
        change min (dist x x) (dist x (-x))=0
        simp [dist_nonneg]
      have p₁ : y≠x := fun e => h (congrArg quotientPoint e.symm)
      have p₂ : y≠-x := fun e => h (Quotient.sound (show signSetoid.r x y from Or.inr (by simp [e])))
      have hy : 0<descend f hn (quotientPoint y) := lt_min (dist_pos.mpr p₁) (dist_pos.mpr p₂)
      obtain ⟨u,v,hu,hv,hxu,hyv,hd⟩ := t2_separation (by rw [hx]; exact hy.ne :
        descend f hn (quotientPoint x) ≠ descend f hn (quotientPoint y))
      exact ⟨_,_,hu.preimage hc,hv.preimage hc,hxu,hyv,hd.preimage _⟩

def radius (b : Tip) (p : FlatQuotient) : ℝ := descend norm norm_neg (translate b p)
def weight (b : Tip) (p : FlatQuotient) : ℝ := cut (radius b p)
def denominator (b : Tip) (p : FlatQuotient) : ℝ :=
  descend denomAt (by intro x; simp [denomAt,centered_neg,Hopf.mass_neg]) (translate b p)
def numerator (b : Tip) (p : FlatQuotient) : Hopf.Ray :=
  descend (Hopf.vector ∘ centered) (by intro x; simp [centered_neg,Hopf.vector_neg]) (translate b p)

@[fun_prop] theorem continuous_radius (b : Tip) : Continuous (radius b) :=
  (continuous_descend norm norm_neg continuous_norm).comp (continuous_translate b)
@[fun_prop] theorem continuous_weight (b : Tip) : Continuous (weight b) := continuous_cut.comp (continuous_radius b)
@[fun_prop] theorem continuous_denominator (b : Tip) : Continuous (denominator b) :=
  (continuous_descend denomAt _ continuous_denomAt).comp (continuous_translate b)
@[fun_prop] theorem continuous_numerator (b : Tip) : Continuous (numerator b) :=
  (continuous_descend _ _ (Hopf.continuous_vector.comp continuous_centered)).comp (continuous_translate b)
@[fun_prop] theorem measurable_radius (b : Tip) : Measurable (radius b) :=
  (measurable_descend norm norm_neg continuous_norm.measurable).comp (measurable_translate b)
@[fun_prop] theorem measurable_weight (b : Tip) : Measurable (weight b) := continuous_cut.measurable.comp (measurable_radius b)
@[fun_prop] theorem measurable_denominator (b : Tip) : Measurable (denominator b) :=
  (measurable_descend denomAt _ continuous_denomAt.measurable).comp (measurable_translate b)
@[fun_prop] theorem measurable_numerator (b : Tip) : Measurable (numerator b) :=
  (measurable_descend _ _ (Hopf.continuous_vector.comp continuous_centered).measurable).comp (measurable_translate b)

theorem radius_mk (b : Tip) (x : Torus) : radius b (quotientPoint x) = dist x (halfPeriod b) := by
  change ‖halfPeriod b+x‖=_
  rw [dist_eq_norm,sub_eq_add_neg,neg_halfPeriod,add_comm]
theorem radius_tip (b : Tip) : radius b (tipPoint b)=0 := by rw [tipPoint,radius_mk,dist_self]
theorem mem_tipBall_iff (b : Tip) (p : FlatQuotient) : p∈tipBall b ↔ radius b p<1/4 := by
  induction p using Quotient.inductionOn with
  | _ x =>
    change x∈quotientPoint ⁻¹' tipBall b ↔ radius b (quotientPoint x)<1/4
    rw [preimage_tipBall,radius_mk]; rfl
theorem weight_tip (b : Tip) : weight b (tipPoint b)=1 := by
  unfold weight
  rw [radius_tip]
  exact cut_one (by norm_num)
theorem weight_off_ball {b : Tip} {p : FlatQuotient} (h : p∉tipBall b) : weight b p=0 :=
  cut_zero (by have k := le_of_not_gt ((mem_tipBall_iff b p).not.mp h); linarith)
theorem weight_other_tip {b c : Tip} (h : b≠c) : weight b (tipPoint c)=0 := by
  apply weight_off_ball
  exact fun hc => disjoint_left.mp (quotient_balls_disjoint h) hc
    ((mem_tipBall_iff c _).mpr (by rw [radius_tip]; norm_num))

theorem denominator_zero_iff (b : Tip) (p : FlatQuotient) : denominator b p=0 ↔ p=tipPoint b := by
  induction p using Quotient.inductionOn with
  | _ x =>
    change denomAt (halfPeriod b+x)=0 ↔ quotientPoint x=tipPoint b
    rw [denomAt_zero_iff]
    constructor
    · intro h
      have e : x = halfPeriod b := by simpa only [neg_halfPeriod] using (eq_neg_of_add_eq_zero_right h)
      exact congrArg quotientPoint e
    · intro h
      have e : x=halfPeriod b := by
        rcases (Quotient.exact h : signSetoid.r x (halfPeriod b)) with he|he
        · exact he
        · exact he.trans (neg_halfPeriod b)
      rw [e,← map_add,tip_double,map_zero]

theorem numerator_tip (b : Tip) : numerator b (tipPoint b)=0 := by
  change Hopf.vector (centered (halfPeriod b+halfPeriod b))=_
  rw [← map_add,tip_double,map_zero]
  have h : centered 0=0 := centered_origin_eq
  rw [h]
  ext i
  fin_cases i <;> simp [Hopf.vector]

theorem size_numerator {b : Tip} {p : FlatQuotient} (h : weight b p≠0) :
    Hopf.size (numerator b p) = denominator b p ^ 2 := by
  induction p using Quotient.inductionOn with
  | _ x =>
    have hr : ‖halfPeriod b+x‖ < 1/8 := lt_of_not_ge (fun hn => h (cut_zero hn))
    change Hopf.size (Hopf.vector (centered (halfPeriod b+x))) = denomAt (halfPeriod b+x)^2
    rw [Hopf.size_vector,denomAt,max_eq_left (by linarith : ‖halfPeriod b+x‖-1/8≤0),add_zero]

theorem radius_translate (b c : Tip) (p : FlatQuotient) : radius c (translate b p) = radius (b+c) p := by
  unfold radius
  rw [←translate_add,add_comm c b]
theorem weight_translate (b c : Tip) (p : FlatQuotient) : weight c (translate b p) = weight (b+c) p := by
  unfold weight
  rw [radius_translate]
theorem denominator_translate (b c : Tip) (p : FlatQuotient) :
    denominator c (translate b p)=denominator (b+c) p := by unfold denominator; rw [←translate_add,add_comm c b]
theorem numerator_translate (b c : Tip) (p : FlatQuotient) :
    numerator c (translate b p)=numerator (b+c) p := by unfold numerator; rw [←translate_add,add_comm c b]

end Ricci5.Kummer
