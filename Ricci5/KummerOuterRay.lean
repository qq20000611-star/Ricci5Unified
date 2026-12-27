import Ricci5.KummerOuterIndependent

/-! # Transversality of the test rays and the power estimate at the terminal slice -/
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

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

theorem reflection_fixed_iff (x : E) : reflect x = x ↔ off x = 0 := by
  constructor
  · intro g
    ext i
    have d := congrArg (fun y : E => y i.succ) g
    change x i.succ = 0
    simp [reflectSign] at d
    linarith
  intro g
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [reflectSign]
  have d : x j.succ = 0 := congrArg (fun y : N => y j) g
  simp [d]

theorem Aligned.off_iff (b : Aligned A) (x : E) :
    off (A.symm x) = 0 ↔ off x = 0 := by
  rw [← reflection_fixed_iff,← reflection_fixed_iff,← A.injective.eq_iff (a:=reflect (A.symm x)),
    b,A.apply_symm_apply]

def event (A : E ≃L[ℝ] E) (a : ℝ) := A.symm (axisPt a)

theorem ray_eq (A : E ≃L[ℝ] E) (a : ℝ) (x : Ix → ℝ) (r : ℝ) :
    ray A a x r = event A a + r • (A.symm (WithLp.toLp 2 x)) := by
  rw [ray,map_add,map_smul,event]

theorem aligned_event (h : Aligned A) (a : ℝ) : off (event A a) = 0 :=
  (h.off_iff _).mpr ((reflection_fixed_iff _).mp (reflect_axis _))

theorem ray_ne (h : Aligned A) {x : Ix → ℝ} (q : ∀ i, 0 < x i) :
    off (A.symm (WithLp.toLp 2 x)) ≠ 0 := by
  intro d
  have v := (h.off_iff _).mp d
  exact (q (Fin.succ (0:Fin 4))).ne' (congrArg (fun u : N => u 0) v)

def TerminalBound (A : E ≃L[ℝ] E) (a c M : ℝ) (f : E → ℝ) :=
  ∀ᶠ y in 𝓝 (event A a), off y ≠ 0 → |f y| ≤ M * ‖y-event A a‖^(c+1) / ‖off y‖

theorem TerminalBound.flat (h : Aligned A) (b : TerminalBound A a c M f) (q : (n:ℝ) < c) :
    FlatTo A a n f := by
  intro x u j k
  let y := A.symm (WithLp.toLp 2 x)
  have l : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have v : Tendsto (ray A a x) (𝓝[>] 0) (𝓝 (event A a)) := by
    change Tendsto (fun r => ray A a x r) _ _
    simpa only [ray_eq,zero_smul,add_zero,y] using!
      (tendsto_const_nhds (x:=event A a)).add (l.smul (tendsto_const_nhds (x:=y)))
  have d : 0 < c-j := sub_pos.mpr ((Nat.cast_le.mpr k).trans_lt q)
  have r : Tendsto (fun r : ℝ => M * ‖y‖^(c+1) / ‖off y‖ * r^(c-j:ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow d.ne',mul_zero] using!
      (l.rpow_const (Or.inr d.le)).const_mul (M * ‖y‖^(c+1) / ‖off y‖)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ r
  filter_upwards [v.eventually b,self_mem_nhdsWithin] with t g p
  have w : 0 < t := p
  have e : off (ray A a x t) = t • off y := by
    rw [ray_eq,map_add,aligned_event h,zero_add,map_smul]
  have g₀ := g (by rw [e]; exact smul_ne_zero w.ne' (ray_ne h u))
  simp only [Function.comp_apply,abs_div,abs_pow,abs_of_pos w]
  apply (div_le_div_of_nonneg_right g₀ (pow_nonneg w.le j)).trans_eq
  rw [e,ray_eq,add_sub_cancel_left,norm_smul,norm_smul,Real.norm_of_nonneg w.le,
    Real.mul_rpow w.le (norm_nonneg _),Real.rpow_add_one w.ne',Real.rpow_sub w,Real.rpow_natCast]
  change M * (t^c * t * ‖y‖^(c+1)) / (t*‖off y‖) / t^j = _
  field_simp

end Ricci5.Outer
