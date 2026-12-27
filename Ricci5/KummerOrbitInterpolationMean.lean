import Ricci5.KummerOrbitInterpolationStep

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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : C2} {r R L : ℝ} {f : C2 → E} {K : Set C2}

omit [NormedSpace ℝ E] in
theorem sample_integral (hk : IsCompact K) (cf : ContinuousOn f K)
    (sub : closedBall x (3*r) ⊆ K) {t : ℝ} (ht : t ∈ Icc (1:ℝ) 3) :
    IntegrableOn (fun v => ‖f (x+t • v)‖^2) (ball (0:C2) r) windowHaar ∧
    (∫ v in ball (0:C2) r, ‖f (x+t • v)‖^2 ∂windowHaar) ≤
      ∫ y in K, ‖f y‖^2 ∂windowHaar := by
  let g := zoom x t t
  let F := fun z => ‖f z‖^2
  have fi : Integrable (K.indicator F) windowHaar :=
    (integrable_indicator_iff hk.measurableSet).mpr ((cf.norm.pow 2).integrableOn_compact hk)
  have tp := zero_lt_one.trans_le ht.1
  have eq : windowHaar.map g = ENNReal.ofReal ((t*t)^2)⁻¹ • windowHaar :=
    zoom_measure x tp tp
  have fm : Integrable (K.indicator F) (windowHaar.map g) := by
    rw [eq];exact fi.smul_measure (by finiteness)
  have gm : AEMeasurable g windowHaar := (zoom_smooth x t t).continuous.measurable.aemeasurable (μ:=windowHaar)
  have hi := (integrable_map_measure fm.aestronglyMeasurable gm).mp fm
  have e : EqOn (fun v => ‖f (x+t • v)‖^2) (K.indicator F ∘ g) (ball 0 r) := by
    intro v hv
    have b : x+t • v ∈ K := by
      apply sub
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos tp]
      exact mul_le_mul ht.2 (mem_ball_zero_iff.mp hv).le (norm_nonneg _) (by norm_num)
    change F (x+t • v) = K.indicator F (x+t • v)
    rw [indicator_of_mem b]
  refine ⟨hi.integrableOn.congr_fun e.symm measurableSet_ball,?_⟩
  rw [setIntegral_congr_fun measurableSet_ball e]
  apply (setIntegral_le_integral hi (Eventually.of_forall fun v =>
    indicator_nonneg (fun _ _ => sq_nonneg _) (g v))).trans
  simp only [Function.comp_apply]
  rw [←integral_map gm fm.aestronglyMeasurable,eq,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,integral_indicator hk.measurableSet]
  exact mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le ht.1 ht.1)))


theorem cubic_mean (hk : IsCompact K) (cf : ContinuousOn f K)
    (sub : closedBall x R ⊆ K) (h : LocalOrder f x R 3 L)
    (lp : 0 ≤ L) (rp : 0 < r) (hr : 3*r ≤ R) :
    unitMass * r^4 * ‖f x‖^2 ≤
      76 * (∫ y in K, ‖f y‖^2 ∂windowHaar) + 4 * (unitMass * r^4) * (L*r^3)^2 := by
  let V := ball (0:C2) r
  have eq : windowHaar.real V = unitMass * r^4 := by
    unfold V
    rw [←rect_same,rect_mass _ rp rp]
    ring
  have aux (t : ℝ) := sample_integral (t:=t) hk cf ((closedBall_subset_closedBall hr).trans sub)
  obtain ⟨a,ha⟩ := aux (t:=3) (by constructor <;> norm_num)
  obtain ⟨b,hb⟩ := aux (t:=2) (by constructor <;> norm_num)
  obtain ⟨c,hc⟩ := aux (t:=1) (by constructor <;> norm_num)
  let μ := windowHaar.restrict V
  have : IsFiniteMeasure μ := ⟨by simp only [μ,Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have d : Integrable (fun _ => (L*r^3)^2) μ := integrable_const _
  have t := ((a.add (b.const_mul 9)).add (c.const_mul 9))
  have le := integral_mono_ae (integrable_const (μ:=μ) (‖f x‖^2)) ((t.add d).const_mul 4)
    ((ae_restrict_mem (μ:=windowHaar) (measurableSet_ball (x:=(0:C2)) (ε:=r))).mono fun v hv =>
      h.samples (mem_ball_zero_iff.mp hv).le hr lp)
  unfold μ V at le
  rw [integral_const,integral_const_mul,integral_add' t d,integral_const,
    integral_add' (a.add (b.const_mul 9)) (c.const_mul 9),integral_add' a (b.const_mul 9),
    integral_const_mul,integral_const_mul] at le
  simp only [Measure.real,Measure.restrict_apply_univ,smul_eq_mul] at le
  unfold Measure.real V at eq
  rw [eq] at le
  linarith only [ha,hb,hc,le]


def cubicFactor (L B : ℝ) := Real.sqrt (76 * B / unitMass + 4 * L^2)

theorem cubic_interpolation (hk : IsCompact K) (cf : ContinuousOn f K)
    (sub : closedBall x R ⊆ K) (h : LocalOrder f x R 3 L)
    (lp : 0 ≤ L) (rp : 0 < r) (hr : 3*r ≤ R) {B : ℝ}
    (mass : (∫ y in K, ‖f y‖^2 ∂windowHaar) ≤ B * (r^5)^2) :
    ‖f x‖ ≤ cubicFactor L B * r^3 := by
  have hp := unitMass_pos
  have e := cubic_mean hk cf sub h lp rp hr
  have sq : ‖f x‖^2 ≤ (76 * B / unitMass + 4 * L^2) * (r^3)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < unitMass * r^4)
    apply e.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left mass (by norm_num : (0:ℝ) ≤ 76)) le_rfl).trans_eq
    field_simp
  apply le_of_sq_le_sq _ (by unfold cubicFactor; positivity)
  rw [mul_pow]
  apply sq.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases ht : 0 ≤ 76 * B / unitMass + 4 * L^2
  · exact (Real.sq_sqrt ht).symm.le
  · exact (le_of_not_ge ht).trans (sq_nonneg _)

theorem cubic_rate {a : ℝ} (ap : 0 < a) :
    (a^(1/5:ℝ))^5 = a ∧ (a^(1/5:ℝ))^3 = a^(3/5:ℝ) := by
  constructor <;> rw [←Real.rpow_mul_natCast ap.le] <;> norm_num

end Ricci5.Kummer.Forms.IndependentMarking
