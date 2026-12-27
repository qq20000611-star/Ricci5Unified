import Ricci5.HeatKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Splitting the five-dimensional lag integral without a scalar upper bound -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A7

/-- The two estimates for the same summand. The value at zero is immaterial. -/
def lag (A B u : ℝ) := min A (B * |u| ^ (-(5/2) : ℝ))

def price (A B : ℝ) := A ^ (3/5 : ℝ) * B ^ (2/5 : ℝ)

variable {A B C h t : ℝ}

theorem lag_nonneg (a : 0 ≤ A) (b : 0 ≤ B) (u : ℝ) : 0 ≤ lag A B u :=
  le_min a (mul_nonneg b (Real.rpow_nonneg (abs_nonneg _) _))

theorem price_nonneg (a : 0 ≤ A) (b : 0 ≤ B) : 0 ≤ price A B :=
  mul_nonneg (Real.rpow_nonneg a _) (Real.rpow_nonneg b _)

theorem lag_measurable (A B : ℝ) : Measurable (lag A B) :=
  measurable_const.min (measurable_const.mul ((continuous_abs.measurable : Measurable (fun u : ℝ => |u|)).pow_const _))

theorem lag_int (a : 0 ≤ A) (b : 0 ≤ B) (x y : ℝ) :
    IntervalIntegrable (lag A B) volume x y := by
  apply IntervalIntegrable.mono_fun' (intervalIntegrable_const (c:=A))
    (lag_measurable A B).aestronglyMeasurable
  exact Eventually.of_forall fun u => (Real.norm_of_nonneg (lag_nonneg a b u)).le.trans
    (min_le_left _ _)

theorem lag_far (a : 0 ≤ A) (b : 0 ≤ B) (d : 0 < h) :
    IntegrableOn (lag A B) (Ioi h) ∧
      (∫ u in Ioi h, lag A B u) ≤ 2/3*B*h ^ (-(3/2) : ℝ) := by
  have i := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5/2:ℝ) < -1) d).const_mul B
  have v (u : ℝ) (l : u ∈ Ioi h) : lag A B u ≤ B * u^(-(5/2):ℝ) := by
    rw [lag,abs_of_pos (d.trans l)]
    exact min_le_right _ _
  have f : IntegrableOn (lag A B) (Ioi h) :=
    Integrable.mono' i (lag_measurable A B).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun u l =>
        (Real.norm_of_nonneg (lag_nonneg a b u)).le.trans (v u l))
  refine ⟨f,(setIntegral_mono_on f i measurableSet_Ioi v).trans_eq ?_⟩
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) d,
    show -(5/2:ℝ)+1 = -(3/2:ℝ) by norm_num]
  ring

theorem lag_split (a : 0 ≤ A) (b : 0 ≤ B) (d : 0 < h) :
    IntegrableOn (lag A B) (Ioi 0) ∧
      (∫ u in Ioi 0, lag A B u) ≤ h*A + 2/3*B*h ^ (-(3/2) : ℝ) := by
  have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le d.le).mp (lag_int a b _ _)
  obtain ⟨j,l⟩ := lag_far a b d
  rw [←Ioc_union_Ioi_eq_Ioi d.le,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i j]
  refine ⟨i.union j,add_le_add ?_ l⟩
  have k := (intervalIntegrable_iff_integrableOn_Ioc_of_le d.le).mp
    (intervalIntegrable_const (μ:=volume) (c:=A))
  refine (setIntegral_mono_on i k measurableSet_Ioc (fun u _ => min_le_left _ _)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left d.le,smul_eq_mul]

end Ricci5.A7
