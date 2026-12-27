import Ricci5.KummerA5Mass

/-! # An exact formula for each packet in physical lag and one Gaussian variable -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def history (p : Params) (f : Fn) (u : Point) (h x : ℝ) :=
  p.strip.indicator f (u.1-h, u.2-Real.sqrt (p.a*h)*x)
def marginalHeat (p : Params) (f : Fn) (u : Point) (h : ℝ) :=
  (∫ x, bell x * history p f u h x) / Z
def share (p : Params) (b h : ℝ) := cut (p.a*h / b^2) / edgeMass
def profile (p : Params) (f : Fn) (u : Point) (b h : ℝ) :=
  share p b h * marginalHeat p f u h

def original (p : Params) (f : Fn) (u : Point) (b t x : ℝ) :=
  p.strip.indicator f (u.1 - b^2 / p.a * t, u.2 - b*x) / p.a

variable {p : Params} {f : Fn} {u : Point} {b t : ℝ}

theorem original_eq (p : Params) (f : Fn) (u : Point) (b t : ℝ) (y : E) :
    sample b (lifted p f) (up p u) (t,y) = original p f u b t (coord y 0) := by
  have e : down p (up p u-δ b (t,y)) = (u.1-b^2/p.a*t,u.2-b*coord y 0) := by
    ext
    · simp only [down,Params.read,up,Params.clock,Prod.fst_sub,δ]
      have := p.speed; field_simp; ring
    simp [down,coord,e,up,δ]
  rw [sample,down_indicator,e]; rfl

theorem original_scale (p : Params) (f : Fn) (u : Point) (d : 0 < b) (x : ℝ) :
    original p f u b t (Real.sqrt t*x) = history p f u (b^2/p.a*t) x / p.a := by
  have h : p.a*(b^2/p.a*t) = b^2*t := by
    rw [←mul_assoc,mul_div_cancel₀ _ p.speed.ne']
  rw [original,history,h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq d.le,mul_assoc]

theorem profile_eq (p : Params) (f : Fn) (u : Point) (d : 0 < b) (t : ℝ) :
    profile p f u b (b^2/p.a*t) =
      p.a / μ₀ * ∫ y : E, K (t,y) * sample b (lifted p f) (up p u) (t,y) := by
  have z : p.a * (b^2/p.a*t) / b^2 = t := by have := p.speed; field_simp
  simp_rw [original_eq]
  rw [profile,share,z,K,lag_integral cut_lag]
  by_cases v : 0 < t
  · simp_rw [original_scale p f u d]
    simp only [←mul_div_assoc,integral_div]
    have e := edgeMass_pos
    have w := Z_pos
    have i := fibre_pos
    have x := p.speed
    unfold marginalHeat
    rw [μ₀_eq]
    field_simp
  rw [cut_lag.outside _ (fun l => v (window_pos l)),zero_div,zero_mul,zero_mul,mul_zero]

theorem integral_profile (d : 0 < b)
    (i : Integrable (fun y => K y * sample b (lifted p f) (up p u) y)) :
    Integrable (profile p f u b) ∧ (∫ h, profile p f u b h) = wave p f b 0 u := by
  have x := p.speed
  rw [Measure.volume_eq_prod ℝ E] at i
  have l : 0 < b^2/p.a := by positivity
  constructor
  · apply (integrable_comp_mul_left_iff _ l.ne').mp
    simp_rw [profile_eq p f u d]
    exact i.integral_prod_left.const_mul _
  have j := Measure.integral_comp_mul_left (profile p f u b) (b^2/p.a)
  rw [abs_of_pos (inv_pos.mpr l),smul_eq_mul] at j
  simp_rw [profile_eq p f u d] at j
  rw [integral_const_mul,←integral_prod _ i] at j
  rw [wave,piece,sp,degree_nil,pow_zero,inv_one,one_mul,jet_nil,avg,Measure.volume_eq_prod ℝ E]
  rw [←div_eq_inv_mul] at j
  rw [(div_eq_iff l.ne').mp j.symm]
  field_simp

theorem Tempered.profile_int (a : Tempered (lifted p f)) (d : 0 < b) (u : Point) :
    Integrable (profile p f u b) ∧ (∫ h, profile p f u b h) = wave p f b 0 u :=
  integral_profile d (a.packet bandK.kernel d _)

end Ricci5.Kummer.Terminal
