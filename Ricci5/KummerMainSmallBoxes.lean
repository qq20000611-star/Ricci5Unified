import Ricci5.KummerMainInputPhase

/-! # Conversion of cap-size forcing estimates to two-point physical bounds -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

variable {E : Triple} {f : Fn} {r C M : ℝ}

def localSize (s : Setup) (l : ℝ) (u : Point) (y : ℝ) :=
  l^((1:ℝ)/200) * y^2 * (1+|Real.log y|) + y^((5:ℝ)/2)/s.L u^4 + y^4/s.L u^2

def CapBound (s : Setup) (l : ℝ) (E : Triple) (f : Fn) (C : ℝ) : Prop :=
  ∀ u ∈ s.domain, let a := s.actual l E u
    Source (cyl s.slab u a) f s.p.α 0 a (C*s.localSize l u a)

def CloseBound (s : Setup) (l : ℝ) (E : Triple) (f : Fn) (M : ℝ) : Prop :=
  ∀ u ∈ s.domain,
    let a := s.actual l E u
    let g := M*s.ρ u^(s.p.γ-s.p.α)
    |f u| ≤ g*a^s.p.α ∧
    ∀ v ∈ s.domain, v.1 ≤ u.1 → ∀ h : ℝ, 0 < h → h < a → distP u v ≤ h →
      |f v - f u| ≤ g*h^s.p.α

theorem actual_length (j : s.Small l) (b : E ∈ s.ball l) (h : u ∈ s.domain) :
    s.actual l E u ≤ 2*s.L u := by
  have a := j.inner h
  have t := j.buffer h
  linarith [(comparable h j.pos b).2,j.long h,ref_pos h j.pos]

theorem actual_weight (j : s.Small l) (b : E ∈ s.ball l) (h : u ∈ s.domain) :
    s.actual l E u ≤ s.ρ u :=
  (actual_length j b h).trans ((fit h).trans (mul_le_of_le_one_left (pos h).le s.p.aperture.2))

theorem other (j : s.Small l) (b : E ∈ s.ball l) (i : u ∈ s.domain) (k : v ∈ s.domain)
    (t : v.1 ≤ u.1) (a : s.actual l E u ≤ r) (d : distP u v ≤ r) : s.actual l E v ≤ 8*r := by
  have z := (close_dist u v).inc d
  rcases le_total r (s.L u) with h|h
  · exact (physical_compare i k j.pos b (z.inc h) t).2.trans
      (mul_le_mul_of_nonneg_left a (by norm_num))
  apply (actual_length j b k).trans
  rcases le_total r 1 with f|f
  · have g : s.L v - s.L u ≤ s.r * (5*r) :=
      (le_abs_self _).trans (scale_diff _ _ s.ap.pos z f)
    linarith only [g,h,z.nn,mul_le_mul_of_nonneg_right s.ap.tiny z.nn]
  linarith [short k]

theorem to_close (j : s.Small l) (b : E ∈ s.ball l)
    (cond : ∀ u ∈ s.domain, ∀ y : ℝ, 0 < y → y ≤ 2*s.ref l u →
      C*s.source l u y < M*s.ρ u^s.p.γ) (h : s.CapBound l E f C) :
    s.CloseBound l E f M := by
  intro u i
  let a := s.actual l E u
  have ap : 0 < a := actual_pos i j.pos b
  have rp := pos i
  have v : C*s.localSize l u a ≤ M*s.ρ u^(s.p.γ-s.p.α)*a^s.p.α := by
    have y := (cond u i a ap (comparable i j.pos b).2).le
    change C*((s.ρ u/a)^s.p.α*s.localSize l u a) ≤ _ at y
    rw [Real.div_rpow rp.le ap.le,←mul_assoc,mul_div_assoc',div_mul_eq_mul_div,
      div_le_iff₀ (by positivity),mul_right_comm C] at y
    rw [Real.rpow_sub rp,←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [y]
  have x := (h u i).mono ap v
  have m := cyl_self (mem i) ap
  dsimp only
  constructor
  · simpa only [Real.rpow_zero,mul_one] using x.sup u m
  intro w k t d e g z
  have y := (close_dist u w).inc z
  have n : w ∈ cyl s.slab u a := by
    refine ⟨mem k,y.space.trans_lt g,sub_nonneg.mpr t,?_⟩
    exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le
      (y.time.trans (pow_le_pow_left₀ e.le g.le _)))
  have o := x.osc m n e z
  rwa [zero_sub,Real.rpow_neg ap.le,mul_assoc _ (a^s.p.α),mul_inv_cancel₀
    (Real.rpow_pos_of_pos ap _).ne',mul_one] at o

end Setup

end Ricci5.Kummer.Main
