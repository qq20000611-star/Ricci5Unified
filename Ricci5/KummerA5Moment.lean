import Ricci5.KummerA5Haar

/-! # Polynomially weighted L¹ control on the six-dimensional space–time cover -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {f : Fn}

def damp (F : Field) (y : Y) := |F y| / size y ^ 7
def total₁ (F : Field) := ∫ y, damp F y
theorem damp_nn (F : Field) (y) : 0 ≤ damp F y :=
  div_nonneg (abs_nonneg _) (pow_pos (size_pos _) _).le
theorem total₁_nn (F : Field) : 0 ≤ total₁ F := integral_nonneg (damp_nn _)

structure Tempered (F : Field) : Prop where
  meas : Measurable F
  int : Integrable (damp F)

theorem damp_meas {F : Field} (m : Measurable F) : Measurable (damp F) := by
  unfold damp; simp only [←Real.norm_eq_abs]
  exact m.norm.div (size_cont.measurable.pow_const 7)

theorem Data₁.meas_lift (a : Data₁ p f) : Measurable (lifted p f) := by
  have c : Continuous (down p) := by unfold down coord Params.read; fun_prop
  exact ((a.meas.comp c.measurable).div_const p.a).indicator (slab_meas _)

def normalMajor (p : Params) (f : Fn) (w : Split) :=
  (flat p f (w.1 + (p.t₀,0)) * normalDecay w.2) / p.a

theorem Data₁.normal (a : Data₁ p f) : Integrable (normalMajor p f) :=
  ((a.flat_bound.1.comp_add_right (p.t₀,0)).mul_prod normal_int).div_const _

theorem normal_formula (p : Params) (f : Fn) :
    (∫ w, normalMajor p f w) = (∫ x, flat p f x) * (∫ x, normalDecay x) / p.a := by
  unfold normalMajor
  rw [integral_div,Measure.volume_eq_prod Point Normal,
    integral_prod_mul (fun x => flat p f (x+(p.t₀,0))) normalDecay,integral_add_right_eq_self]

theorem nn_normal (w : Normal) : 0 ≤ normalDecay w := by unfold normalDecay; positivity

theorem down_indicator (p : Params) (f : Fn) (y : Y) :
    lifted p f y = p.strip.indicator f (down p y) / p.a := by
  by_cases s : y ∈ slab p.length
  · rw [lifted_eq _ s,indicator_of_mem (down_mem s)]
  rw [lifted_off _ s,indicator_of_notMem,zero_div]
  intro h
  apply s
  have k := p.elapsed h
  rwa [down,p.clock_read] at k

theorem normal_dom (p : Params) (f : Fn) (y : Y) :
    damp (lifted p f) y ≤ normalMajor p f (splitLift p y) := by
  have e : (splitLift p y).1 + (p.t₀,0) = down p y := Prod.ext rfl (add_zero _)
  have h : (1+|(down p y).2|)^2 * (1+‖(splitLift p y).2‖)^5 ≤ size y ^ 7 := by
    rw [show 7 = 2+5 by rfl,pow_add]
    apply mul_le_mul (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl ((coord_le y.2 0).trans (norm_snd_le y))) _)
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (norm_normal p y)) _)
      (by positivity) (by have := size_pos y; positivity)
  rw [damp,down_indicator,normalMajor,e,flat,normalDecay,Real.rpow_neg (by positivity),
    Real.rpow_ofNat,abs_div,abs_of_pos p.speed]
  let A := |p.strip.indicator f (down p y)|
  calc
    _ = A / size y ^ 7 / p.a := by ring
    _ ≤ A / ((1+|(down p y).2|)^2 * (1+‖(splitLift p y).2‖)^5) / p.a :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h)
        p.speed.le
    _ = _ := by simp only [A,div_eq_mul_inv,mul_inv,mul_assoc]

def liftCost (p : Params) := jac (splitLift p) * (tileCost * (∫ w, normalDecay w) / p.a)
theorem liftCost_nn (p : Params) : 0 ≤ liftCost p :=
  mul_nonneg (jac_nn _) (div_nonneg (mul_nonneg tileCost_nn (integral_nonneg nn_normal)) p.speed.le)

theorem Data₁.lift_bound (a : Data₁ p f) :
    Tempered (lifted p f) ∧ total₁ (lifted p f) ≤ liftCost p * mass₁ p f := by
  obtain ⟨h,e⟩ := transport₁ (splitLift p) a.normal
  have j : Integrable (damp (lifted p f)) :=
    h.mono' (damp_meas a.meas_lift).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg (damp_nn _ _)]; exact normal_dom _ _ _)
  refine ⟨⟨a.meas_lift,j⟩,(integral_mono j h (fun y => normal_dom _ _ _)).trans ?_⟩
  rw [e,normal_formula]
  calc
    _ ≤ jac (splitLift p) * (tileCost * mass₁ p f * (∫ w, normalDecay w) / p.a) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right a.flat_bound.2 (integral_nonneg nn_normal)) p.speed.le) (jac_nn _)
    _ = _ := by unfold liftCost; ring

end Ricci5.Kummer.Terminal
