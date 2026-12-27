import Ricci5.KummerQuotientData


/-! Compact replacement of the sixteen tips by the Hopf two-spheres.
It is defined by closed equations. No action or family of exceptional fibres
is supplied as an input. The first projection is the blowdown. -/
noncomputable section
open Set Function Metric MeasureTheory
namespace Ricci5.Kummer

section
variable [flatShapeData : FlatShape]

abbrev Ambient := FlatQuotient × (Tip → Hopf.Ray)
def Fits (x : Ambient) : Prop := ∀ b, Hopf.size (x.2 b) = weight b x.1^2 ∧
  denominator b x.1 • x.2 b = weight b x.1 • numerator b x.1
def Resolved := {x : Ambient // Fits x}
instance : TopologicalSpace Resolved := inferInstanceAs (TopologicalSpace {x : Ambient // Fits x})
instance : MeasurableSpace Resolved := inferInstanceAs (MeasurableSpace {x : Ambient // Fits x})
instance : T2Space Resolved := inferInstanceAs (T2Space {x : Ambient // Fits x})

def blowdown (y : Resolved) : FlatQuotient := y.1.1
def direction (b : Tip) (y : Resolved) : Hopf.Ray := y.1.2 b
@[fun_prop] theorem continuous_blowdown : Continuous blowdown := continuous_fst.comp continuous_subtype_val
@[fun_prop] theorem continuous_direction (b : Tip) : Continuous (direction b) :=
  (continuous_apply b).comp (continuous_snd.comp continuous_subtype_val)
@[fun_prop] theorem measurable_blowdown : Measurable blowdown := measurable_fst.comp measurable_subtype_coe
@[fun_prop] theorem measurable_direction (b : Tip) : Measurable (direction b) :=
  (measurable_pi_apply b).comp (measurable_snd.comp measurable_subtype_coe)

theorem closed_equations : IsClosed {x : Ambient | Fits x} := by
  simp only [Fits,setOf_forall]
  apply isClosed_iInter
  intro b
  exact (isClosed_eq (Hopf.continuous_size.comp ((continuous_apply b).comp continuous_snd))
    (((continuous_weight b).comp continuous_fst).pow 2)).inter
    (isClosed_eq (((continuous_denominator b).comp continuous_fst).smul ((continuous_apply b).comp continuous_snd))
      (((continuous_weight b).comp continuous_fst).smul ((continuous_numerator b).comp continuous_fst)))

instance resolvedCompact : CompactSpace Resolved := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_univ.prod (isCompact_closedBall (0 : Tip → Hopf.Ray) 1)).of_isClosed_subset closed_equations
  intro x hx
  refine ⟨mem_univ _, ?_⟩
  rw [mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro b
  apply Hopf.ray_norm_le_one
  rw [(hx b).1]
  exact (sq_le_one_iff₀ (cut_nonneg _)).mpr (cut_le_one _)

def selected (e : Hopf.Sphere) (b : Tip) (p : FlatQuotient) : Hopf.Ray :=
  if denominator b p=0 then e.1 else (weight b p / denominator b p) • numerator b p

theorem selected_fits (e : Hopf.Sphere) (p : FlatQuotient) : Fits (p, fun b => selected e b p) := by
  intro b
  change Hopf.size (selected e b p)=_ ∧ denominator b p • selected e b p = _
  by_cases hd : denominator b p=0
  · obtain rfl := (denominator_zero_iff b p).mp hd
    simp [selected,hd,weight_tip,numerator_tip,e.property]
  · simp only [selected,if_neg hd,Hopf.size_smul,smul_smul]
    constructor
    · by_cases hw : weight b p=0
      · simp [hw]
      · rw [size_numerator hw]; field_simp
    · rw [show denominator b p * (weight b p / denominator b p) = weight b p by field_simp]

def lift (e : Hopf.Sphere) (p : FlatQuotient) : Resolved := ⟨(p, fun b => selected e b p),selected_fits e p⟩
@[simp] theorem blowdown_lift (e p) : blowdown (lift e p)=p := rfl
theorem blowdown_surjective : Surjective blowdown := fun p => ⟨lift Hopf.north p,rfl⟩

def regular : Set FlatQuotient := (range tipPoint)ᶜ
theorem regular_iff (p : FlatQuotient) : p∈regular ↔ ∀ b, denominator b p≠0 := by
  constructor
  · intro h b hd
    exact h ⟨b,((denominator_zero_iff b p).mp hd).symm⟩
  · rintro h ⟨b,hb⟩
    exact h b ((denominator_zero_iff b p).mpr hb.symm)
theorem regular_open : IsOpen regular := Set.finite_range tipPoint |>.isClosed |>.isOpen_compl

theorem direction_of_regular (y : Resolved) (h : blowdown y∈regular) (b : Tip) :
    direction b y = (weight b (blowdown y) / denominator b (blowdown y)) • numerator b (blowdown y) := by
  have hd := (regular_iff _).mp h b
  have he := congrArg (fun w : Hopf.Ray => (denominator b (blowdown y))⁻¹ • w) (y.property b).2
  change (denominator b (blowdown y))⁻¹ • (denominator b (blowdown y) • direction b y) =
    (denominator b (blowdown y))⁻¹ • (weight b (blowdown y) • numerator b (blowdown y)) at he
  simpa only [smul_smul,inv_mul_cancel₀ hd,one_smul,div_eq_inv_mul] using he

theorem lift_regular_inverse (y : Resolved) (h : blowdown y∈regular) (e : Hopf.Sphere) :
    lift e (blowdown y)=y := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  funext b
  change selected e b (blowdown y)=direction b y
  rw [selected, if_neg ((regular_iff _).mp h b),direction_of_regular y h]

theorem continuous_regular_lift (e : Hopf.Sphere) : Continuous (fun p : regular => lift e p) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk continuous_subtype_val
  apply continuous_pi
  intro b
  change Continuous fun p : regular => selected e b p
  simp only [selected,if_neg ((regular_iff _).mp (Subtype.property _) b)]
  exact (((continuous_weight b).comp continuous_subtype_val).div
    ((continuous_denominator b).comp continuous_subtype_val) (fun p => (regular_iff _).mp p.property b)).smul
      ((continuous_numerator b).comp continuous_subtype_val)

def regularHomeomorph : (blowdown ⁻¹' regular) ≃ₜ regular where
  toFun y := ⟨blowdown y,y.property⟩
  invFun p := ⟨lift Hopf.north p,p.property⟩
  left_inv y := Subtype.ext (lift_regular_inverse _ y.property _)
  right_inv _ := rfl
  continuous_toFun := (continuous_blowdown.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_regular_lift _).subtype_mk _

def bolt (b : Tip) (v : Hopf.Sphere) : Resolved := lift v (tipPoint b)
theorem direction_bolt (b c : Tip) (v : Hopf.Sphere) : direction c (bolt b v) = if c=b then v.1 else 0 := by
  change selected v c (tipPoint b) = _
  by_cases h : c=b
  · subst c
    simp [selected,(denominator_zero_iff b _).mpr rfl]
  · have hn : denominator c (tipPoint b)≠0 := fun he => h (quotient_tip_injective ((denominator_zero_iff c _).mp he).symm)
    simp [selected,hn,weight_other_tip h,h]

theorem bolt_fibre_inverse (b : Tip) (y : Resolved) (hy : blowdown y=tipPoint b) :
    ∃! v : Hopf.Sphere, bolt b v=y := by
  have hs := (y.property b).1
  change Hopf.size (direction b y)=weight b (blowdown y)^2 at hs
  rw [hy, weight_tip,one_pow] at hs
  refine ⟨⟨direction b y,hs⟩,?_,?_⟩
  · apply Subtype.ext
    apply Prod.ext hy.symm
    funext c
    change direction c (bolt b _) = direction c y
    rw [direction_bolt]
    by_cases hc : c=b
    · simp [hc]
    · rw [if_neg hc]
      have hj := (y.property c).1
      change Hopf.size (direction c y) = weight c (blowdown y)^2 at hj
      rw [hy,weight_other_tip hc,zero_pow (by decide : 2≠0)] at hj
      exact ((Hopf.size_eq_zero_iff _).mp hj).symm
  · intro w hw
    exact Subtype.ext (by simpa [direction_bolt] using congrArg (direction b) hw)

@[fun_prop] theorem continuous_bolt (b : Tip) : Continuous (bolt b) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk continuous_const
  apply continuous_pi
  intro c
  change Continuous fun v => direction c (bolt b v)
  simp only [direction_bolt]
  split_ifs <;> fun_prop

end

def boltHomeomorph [flatShapeData : FlatShape] (b : Tip) : Hopf.Sphere ≃ₜ {y : Resolved // blowdown y=tipPoint b} where
  toFun v := ⟨bolt b v,rfl⟩
  invFun y := ⟨direction b y.1, by
    have h := (y.1.property b).1
    change Hopf.size (direction b y.1) = weight b (blowdown y.1)^2 at h
    simpa only [y.property,weight_tip,one_pow] using h⟩
  left_inv v := Subtype.ext (by simp [direction_bolt])
  right_inv y := by
    obtain ⟨v,hv,-⟩ := bolt_fibre_inverse b y.1 y.property
    apply Subtype.ext
    refine (congrArg (bolt b) (Subtype.ext ?_)).trans hv
    change direction b y.1 = v.1
    rw [← hv]
    simp [direction_bolt]
  continuous_toFun := (continuous_bolt b).subtype_mk _
  continuous_invFun := ((continuous_direction b).comp continuous_subtype_val).subtype_mk _

end Ricci5.Kummer
