import Ricci5.KummerB3Cylinder
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A terminal integral equation with no continuity assumed at the final time

The unknown is conjugated by exp(2Mt) on the entire compact time interval.
This gives a strict contraction without subdividing time or requiring a
terminal value of the drift.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology intervalIntegral
open scoped NNReal
namespace Ricci5.Kummer.Projection

structure BoundedDrift where
  U : ℝ
  T : ℝ
  M : ℝ
  d : ℝ → ℝ → ℝ
  time : U < T
  pos : 0 < M
  bound : ∀ x ∈ Icc U T, ∀ z, |d z x| ≤ M
  lip : ∀ x ∈ Icc U T, ∀ z z', |d z x - d z' x| ≤ M*|z-z'|
  cont : ∀ q : ℝ → ℝ, ContinuousOn q (Ioo U T) → ContinuousOn (fun t => d (q t) t) (Ioo U T)

theorem integrable_bounded_open {U T K : ℝ} {f : ℝ → ℝ} (hu : U ≤ T)
    (hf : ContinuousOn f (Ioo U T)) (hb : ∀ x ∈ Icc U T, |f x| ≤ K) :
    IntervalIntegrable f volume U T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu,integrableOn_Icc_iff_integrableOn_Ioo]
  apply (integrableOn_const (C := K) (s := Ioo U T) (μ := volume)
    ((measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne).mono'
    (hf.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_eq_abs]
  exact hb x (Ioo_subset_Icc_self hx)

theorem restrict_tail {U T x : ℝ} {f : ℝ → ℝ} (hx : x ∈ Icc U T)
    (hf : IntervalIntegrable f volume U T) : IntervalIntegrable f volume x T := by
  apply hf.mono_set
  rw [uIcc_of_le hx.2,uIcc_of_le (hx.1.trans hx.2)]
  exact Icc_subset_Icc hx.1 le_rfl

theorem continuous_primitive {U T : ℝ} {f : ℝ → ℝ} (hu : U ≤ T)
    (hf : IntervalIntegrable f volume U T) :
    ContinuousOn (fun s => ∫ t in s..T, f t) (Icc U T) := by
  have h := continuousOn_primitive_interval' hf (right_mem_uIcc (a := U) (b := T))
  rw [uIcc_of_le hu] at h
  exact h.neg.congr fun x _ => integral_symm _ _

namespace BoundedDrift
variable (b : BoundedDrift)

abbrev Path := C(Icc b.U b.T, ℝ)
def weight (x : ℝ) := exp (2*b.M*x)
theorem weight_pos (x) : 0 < b.weight x := exp_pos _
def read (q : b.Path) (x : ℝ) := q (projIcc b.U b.T b.time.le x)/b.weight x
theorem read_eq (q : b.Path) {x} (hx : x ∈ Icc b.U b.T) :
    b.read q x = q ⟨x,hx⟩ / b.weight x := by rw [read,projIcc_of_mem _ hx]

theorem read_cont (q : b.Path) : Continuous (b.read q) := by
  exact (q.continuous.comp continuous_projIcc).div (by unfold weight; fun_prop)
    (fun x => (b.weight_pos x).ne')

def source (q : b.Path) (t : ℝ) := b.d (b.read q t) t
theorem source_int (q : b.Path) : IntervalIntegrable (b.source q) volume b.U b.T :=
  integrable_bounded_open b.time.le (b.cont _ (b.read_cont q).continuousOn)
    (fun x hx => b.bound x hx _)

def iterate (q : b.Path) : b.Path where
  toFun x := b.weight x * ∫ t in x.val..b.T, b.source q t
  continuous_toFun := (by unfold weight; fun_prop : Continuous (fun x : Icc b.U b.T =>
    b.weight x)).mul (continuousOn_iff_continuous_domRestrict.mp
      (continuous_primitive b.time.le (b.source_int q)))

theorem compare (q p : b.Path) (t : ℝ) (ht : t ∈ Icc b.U b.T) :
    ‖b.source q t-b.source p t‖ ≤ b.M*dist q p/b.weight t := by
  rw [norm_eq_abs,source,source]
  apply (b.lip _ ht _ _).trans
  rw [read_eq _ _ ht,read_eq _ _ ht,← sub_div,abs_div,abs_of_pos (b.weight_pos t),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist _) b.pos.le)
      (b.weight_pos t).le

theorem majorant {x : ℝ} (D : ℝ) (hD : 0 ≤ D) :
    (∫ t in x..b.T, b.M*D/b.weight t) ≤ D/2/b.weight x := by
  let F (t : ℝ) := -(D/2)/b.weight t
  have der (t : ℝ) : HasDerivAt F (b.M*D/b.weight t) t := by
    have h := (hasDerivAt_const t (-(D/2))).div (((hasDerivAt_id' t).const_mul (2*b.M)).exp)
      (b.weight_pos t).ne'
    convert h using 1
    · rfl
    · unfold weight; field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt (f := F) (fun t _ => der t)
    (Continuous.intervalIntegrable (continuous_const.div (by unfold weight; fun_prop)
      (fun t => (b.weight_pos t).ne')) _ _)]
  unfold F
  rw [neg_div,neg_div,sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr
    (div_nonneg (by positivity) (b.weight_pos _).le))

theorem contract : ContractingWith (1/2 : ℝ≥0) b.iterate := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun q p =>
    (ContinuousMap.dist_le (by positivity)).mpr fun x => ?_⟩
  have h₁ := restrict_tail x.property (b.source_int q)
  have h₂ := restrict_tail x.property (b.source_int p)
  have h3 := norm_integral_le_of_norm_le (f := fun t => b.source q t-b.source p t)
    (g := fun t => b.M*dist q p/b.weight t) (μ := volume) x.property.2
    (Eventually.of_forall fun t ht => b.compare q p t ⟨x.property.1.trans ht.1.le,ht.2⟩)
    (Continuous.intervalIntegrable (continuous_const.div (by unfold weight; fun_prop)
      (fun t => (b.weight_pos t).ne')) _ _)
  rw [integral_sub h₁ h₂] at h3
  have h := h3.trans (b.majorant _ dist_nonneg)
  rw [dist_eq_norm]
  change ‖b.weight x * (∫ t in x.val..b.T, b.source q t) -
    b.weight x * (∫ t in x.val..b.T, b.source p t)‖ ≤ _
  rw [← mul_sub, norm_mul, Real.norm_eq_abs,abs_of_pos (b.weight_pos _)]
  apply (mul_le_mul_of_nonneg_left h (b.weight_pos _).le).trans_eq
  push_cast
  have := b.weight_pos x
  field_simp

end BoundedDrift
end Ricci5.Kummer.Projection
