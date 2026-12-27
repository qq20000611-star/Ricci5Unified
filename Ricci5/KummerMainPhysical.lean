import Ricci5.KummerMainBand

/-! # The marked direction and the small-box estimates for the perturbed period -/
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

variable {E : Triple} {V : Jet}

theorem framing (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    let p := s.period l E u
    Quaternion.normSq (lift p) = 1 ∧ -(1/2:ℝ) ≤ (lift p).re ∧
      lift p * imaginary 1 0 0 * star (lift p) =
      imaginary (p 0/magnitude p) (p 1/magnitude p) (p 2/magnitude p) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) lift p := by
  have q := ref_pos h a
  have z := (by positivity : 0 < s.ref l u ^ 2 / 4).trans_le (horizontal_lower h a b)
  exact ⟨lift_unit z,lift_re_lower z (in_band h a b),lift_carries z,lift_smoothAt z⟩

theorem length_le (h : u ∈ s.domain) : s.L u ≤ s.ρ u := by
  have k := mul_le_mul_of_nonneg_right s.p.aperture.2 (pos h).le
  linarith [fit h,length h]

theorem zoom {D : Set Point} {M q r t α : ℝ}
    (f : Full D V α q r M) (m : 0 ≤ M) (d : 0 < t) (x : t ≤ r) (p : 0 < α) :
    Full D V α 0 t (M * r^q) := by
  have e (a : ℝ) (k : 0 ≤ a) : M*r^(q-a) ≤ M*r^q*t^(0-a) := by
    rw [zero_sub,Real.rpow_sub (d.trans_le x),Real.rpow_neg d.le,← div_eq_mul_inv,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Real.rpow_nonneg (d.trans_le x).le _)
        (Real.rpow_pos_of_pos d _) (Real.rpow_le_rpow d.le x k)) m
  have g := e (2+α) (by positivity)
  rw [← sub_sub,← sub_sub] at g
  exact ⟨fun i => (f.sup i).mono (e _ (deg_nn _)),f.hess.mono g,f.rate.mono g,f.tick.mono g⟩

theorem Entry.zoomed (j : s.Entry l V) (h : u ∈ s.domain) (a : 0 < l) :
    Full (cyl s.slab u (2*s.L u)) V s.p.α 0 (s.L u) (s.ref l u^2/16) := by
  have z := zoom (j.boxes u h) (s.budget_nn l) (length h) (length_le h) s.p.holder.pos
  rw [Real.rpow_natCast] at z
  exact (z.mono (length h) (budget_lt h a)).restrict
    (cyl_inc _ _ (by have := length h; positivity) (fit h))

theorem initial_full (h : u ∈ s.domain) (a : 0 < l) (i : Fin 3) :
    Full (cyl s.slab u (2*s.L u)) (s.initial l i) s.p.α 0 (s.L u) (3*s.ref l u^2) := by
  fin_cases i
  · exact ref_full h a 0
  · exact ref_full h a 1
  · exact (Full.zero _ _ _ _).mono (length h) (by positivity)

theorem physical_full (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) (i : Fin 3) :
    Full (cyl s.slab u (2*s.L u)) (s.field l E i) s.p.α 0 (s.L u)
      (16*s.actual l E u^2) := by
  refine ((initial_full h a i).add ((b i).zoomed h a)).mono (length h) ?_
  rw [actual_sq]
  linarith only [size_lower h a b,sq_nonneg (s.ref l u)]

theorem physical_compare (h : u ∈ s.domain) (k : v ∈ s.domain) (a : 0 < l)
    (b : E ∈ s.ball l) (c : Close u v (s.L u)) (t : v.1 ≤ u.1) :
    s.actual l E u/8 ≤ s.actual l E v ∧ s.actual l E v ≤ 8*s.actual l E u := by
  obtain ⟨_,_,x,y⟩ := compare h a c t
  obtain ⟨x₁,x₂⟩ := comparable h a b
  obtain ⟨y₁,y₂⟩ := comparable k a b
  constructor <;> linarith

end Setup

end Ricci5.Kummer.Main
