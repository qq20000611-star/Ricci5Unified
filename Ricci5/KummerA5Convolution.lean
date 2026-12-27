import Ricci5.KummerA5History

/-! # The actual one-dimensional Duhamel integral on a periodic lift -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def gaussian (a h x : ℝ) := Real.exp (-(x^2)/(4*(a*h))) / Real.sqrt (4*Real.pi*(a*h))
def convolution (p : Params) (f : Fn) (u : Point) (h : ℝ) :=
  ∫ x, gaussian p.a h x * f (u.1-h,u.2-x)
def integralHeat (p : Params) (f : Fn) (u : Point) :=
  ∫ h in Ioc 0 (u.1-p.t₀), convolution p f u h

variable {p : Params} {u : Point} {h : ℝ} {f : Fn}

theorem convolution_eq (f : Fn) (a : u ∈ p.strip) (d : h ∈ Ioc 0 (u.1-p.t₀)) :
    convolution p f u h = marginalHeat p f u h := by
  have t : u.1-h ∈ p.I := ⟨by linarith [d.2], (sub_le_self _ d.1.le).trans a.2⟩
  have x := mul_pos p.speed d.1
  have w := Real.sqrt_pos_of_pos x
  have e (r : ℝ) : gaussian p.a h (Real.sqrt (p.a*h)*r) =
      bell r / (Z * Real.sqrt (p.a*h)) := by
    unfold gaussian bell Z
    rw [Real.sqrt_mul (show 0 ≤ 4*Real.pi by positivity),mul_pow,Real.sq_sqrt x.le,
      show -(p.a*h*r^2)/(4*(p.a*h)) = -(1/4:ℝ)*r^2 by field_simp [p.speed.ne',d.1.ne']]
  have g (r : ℝ) : f (u.1-h,u.2-Real.sqrt (p.a*h)*r) = history p f u h r :=
    (indicator_of_mem (show (u.1-h,u.2-Real.sqrt (p.a*h)*r) ∈ p.strip from t) _).symm
  have i := Measure.integral_comp_mul_left
    (fun r => gaussian p.a h r * f (u.1-h,u.2-r)) (Real.sqrt (p.a*h))
  simp_rw [e,g,div_mul_eq_mul_div,integral_div,abs_of_pos (inv_pos.mpr w),smul_eq_mul] at i
  rw [←div_eq_inv_mul,←div_div] at i
  exact div_left_inj' w.ne' |>.mp i.symm

theorem Input₁.integral_eq {c ε M : ℝ} {n : ℕ} (a : Input₁ p c ε f M)
    (l : level p n ≤ ε) (h : Box p c (level p n) u) :
    IntegrableOn (convolution p f u) (Ioc 0 (u.1-p.t₀)) ∧ flow p f 0 u = integralHeat p f u := by
  obtain ⟨i,e⟩ := a.marginal l h
  have z : EqOn (convolution p f u) (marginalHeat p f u) (Ioc 0 (u.1-p.t₀)) :=
    fun _ m => convolution_eq f h.mem m
  exact ⟨i.congr_fun z.symm measurableSet_Ioc,e.trans (setIntegral_congr_fun measurableSet_Ioc z.symm)⟩

end Ricci5.Kummer.Terminal
