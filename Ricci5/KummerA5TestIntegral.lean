import Ricci5.KummerA5TestData

/-! # A nonzero Duhamel calculation with all spatial coefficients known -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace PowerTest
def primitive (p : Params) (t : ℝ) := (p.T-t)^(p.m+2) / ((p.m:ℝ)+2)

variable {p : Params} {b : Pattern} {u : Point} {r h : ℝ}

theorem primitive_pos (p : Params) : 0 < primitive p p.t₀ :=
  div_pos (pow_pos (sub_pos.mpr p.span) _) (by positivity)

theorem read (b : Pattern) (m : u ∈ p.strip) : (force p b).src u = (p.T-u.1)^(p.m+1) :=
  ((datum p b).read m).symm

theorem marginal_value (b : Pattern) (m : u ∈ p.strip) (v : h ∈ past p u) :
    marginalHeat p (force p b).src u h = ((p.T-u.1)+h)^(p.m+1) := by
  have e (x) : history p (force p b).src u h x = ((p.T-u.1)+h)^(p.m+1) := by
    have i : (u.1-h,u.2-Real.sqrt (p.a*h)*x) ∈ p.strip :=
      ⟨by change p.t₀ ≤ u.1-h; linarith [v.2],(sub_le_self _ v.1.le).trans m.2⟩
    rw [history,indicator_of_mem i,read _ i,sub_sub_eq_add_sub]
    simp only [add_sub_right_comm]
  simp_rw [marginalHeat,e,integral_mul_const,bell_integral]
  field_simp [Z_pos.ne']

theorem duhamel_value (b : Pattern) (m : u ∈ p.strip) :
    flow p (force p b).src 0 u = primitive p p.t₀ - primitive p u.1 := by
  have e : EqOn (convolution p (force p b).src u)
      (fun h => ((p.T-u.1)+h)^(p.m+1)) (past p u) :=
    fun _ v => (convolution_eq _ m v).trans (marginal_value b m v)
  unfold past at e
  rw [((force p b).global.integral (norm_nonneg _) m).2,integralHeat,
    setIntegral_congr_fun measurableSet_Ioc e]
  rw [←intervalIntegral.integral_of_le (sub_nonneg.mpr m.1),
    intervalIntegral.integral_comp_add_left (fun x => x^(p.m+1)),integral_pow,
    add_zero,sub_add_sub_cancel,primitive,primitive]
  push_cast
  ring

theorem slice_eq (b : Pattern) (t x y h : ℝ) :
    history p (force p b).src (t,x) h = history p (force p b).src (t,y) h := by
  ext w
  let c := Real.sqrt (p.a*h)*w
  by_cases s : t-h ∈ p.I
  · have v (z : ℝ) : (t-h,z-c) ∈ p.strip := s
    rw [history,history,indicator_of_mem (v x),indicator_of_mem (v y),read _ (v x),read _ (v y)]
  have v (z : ℝ) : (t-h,z-c) ∉ p.strip := s
  rw [history,history,indicator_of_notMem (v x),indicator_of_notMem (v y)]

theorem high_wave (b : Pattern) (d : 0 < r) (j : ℕ) (t x : ℝ) :
    wave p (force p b).src r (j+1) (t,x) = 0 := by
  have a := of_bounded ((force p b).global.lift (norm_nonneg _)).data
  induction j generalizing x with
  | zero =>
    have e : (fun x => wave p (force p b).src r 0 (t,x)) =
        fun _ => wave p (force p b).src r 0 (t,0) := by
      ext y
      rw [←(a.profile_int d _).2,←(a.profile_int d _).2]
      simp only [profile,marginalHeat,slice_eq (p:=p) b t y 0]
    have w := a.wave_space d 0 t x
    rw [e] at w
    exact w.unique (hasDerivAt_const _ _)
  | succ j ih =>
    have w := a.wave_space d (j+1) t x
    rw [funext ih] at w
    exact w.unique (hasDerivAt_const _ _)
end PowerTest

end Ricci5.Kummer.Terminal
