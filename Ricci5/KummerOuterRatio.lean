import Ricci5.KummerOuterUpper

/-! # Weighted quotient on the periodic cover and its continuous trace along every marked axis -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a r k : ℝ} {P Q : ℝ → ℝ} {B : Cover} {j : Ix}

def quotient (B : Cover) (F : Field) (z : Y) :=
  F z * depth B z.2 / (1 + (pen B * depth B z.2 + charge B * z.1)*depth B z.2)

structure Border (B : Cover) (T M : ℝ) (F : Field) : Prop where
  periodic : Periodic B T F
  bound : ∀ z ∈ slab T, |F z| * B.radius.ρ z.2 ≤ M
  continuous : ∀ z ∈ slab T, 0 < B.radius.ρ z.2 → ContinuousWithinAt F (slab T) z
  initial : ∀ x, 0 < B.radius.ρ x → F (0,x) = 0

@[fun_prop] theorem depth_cont (B : Cover) : Continuous (depth B) :=
  (B.radius.cont.pow 2).min continuous_const

theorem depth_nn (B : Cover) (x : E) : 0 ≤ depth B x :=
  le_min (sq_nonneg _) (cap_pos _).le

theorem Border.numerator (h : Border B T M F) :
    ContinuousOn (fun z => F z * depth B z.2) (slab T) := by
  intro z k
  by_cases p : 0 < B.radius.ρ z.2
  · exact (h.continuous z k p).mul ((depth_cont B).comp continuous_snd).continuousWithinAt
  have a := le_antisymm (not_lt.mp p) (B.radius.nn z.2)
  have d : depth B z.2 = 0 := by simp [depth,a,(cap_pos B).le]
  have u := (((B.radius.cont.comp continuous_snd).continuousWithinAt (x:=z) (s:=slab T)).tendsto).const_mul M
  simp only [Function.comp_def,a,mul_zero] at u
  change Tendsto _ _ (𝓝 (F z * depth B z.2))
  rw [d,mul_zero]
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ u
  filter_upwards [self_mem_nhdsWithin] with y b
  simp only [Function.comp_apply,abs_mul,abs_of_nonneg (depth_nn B y.2)]
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg (F y))).trans
    (by rw [sq,← mul_assoc]; exact mul_le_mul_of_nonneg_right (h.bound _ b) (B.radius.nn _))

theorem Border.ratio (h : Border B T M F) : ContinuousOn (quotient B F) (slab T) := by
  intro z b
  have g : Continuous (fun z : Y => 1+(pen B*depth B z.2+charge B*z.1)*depth B z.2) := by fun_prop
  unfold quotient
  refine (h.numerator z b).div g.continuousWithinAt ?_
  have d := depth_nn B z.2
  have k := pen_pos B
  have l := charge_pos B
  have p : 0 ≤ z.1 := b.1
  exact ne_of_gt (by positivity)

theorem Border.period (h : Border B T M F) : Periodic B T (quotient B F) := by
  intro v p z k
  simp only [quotient,h.periodic _ p z k,depth,B.periodic p]

theorem quotient_eq (F : Field) (k : 0 < B.radius.ρ z.2) :
    quotient B F z = F z / (poleValue B z.2 + charge B*z.1) := by
  have h := depth_pos k
  rw [quotient,poleValue,bubble,add_assoc,← one_div,div_add' _ _ _ h.ne']
  simp only [div_div_eq_mul_div]

end Ricci5.Outer
