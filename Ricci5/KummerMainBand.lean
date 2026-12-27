import Ricci5.KummerMainBall

/-! # All three components in the equatorial band -/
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

variable {E : Triple}

theorem horizontal_lower (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    s.ref l u ^ 2 / 4 ≤ horizontal (s.period l E u) := by
  let p := s.period l E u
  let U : Phase := ![s.field l E 0,s.field l E 1]
  have x : |s.base l 0 .v u| ≤ horizontal p + s.ref l u^2/16 := by
    calc
      _ = |U 0 .v u - E 0 .v u| := by simp [U,field,initial]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (le_mag U u 0) ((b 0).cost h a))
  have y : |s.base l 1 .v u| ≤ horizontal p + s.ref l u^2/16 := by
    calc
      _ = |U 1 .v u - E 1 .v u| := by simp [U,field,initial]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (le_mag U u 1) ((b 1).cost h a))
  change _ ≤ horizontal p
  linarith only [x,y,mag_le (s.base l) u,s.reference_sq l u,sq_nonneg (s.ref l u)]

theorem horizontal_upper (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    horizontal (s.period l E u) ≤ 3*s.ref l u ^ 2 := by
  let U : Phase := ![s.field l E 0,s.field l E 1]
  have g (i : Fin 2) : |s.base l i .v u| ≤ s.ref l u^2 := by
    rw [reference_sq]; exact le_mag _ _ _
  change mag U u ≤ _
  have x : |U 0 .v u| ≤ s.ref l u^2 + s.ref l u^2/16 :=
    (abs_add_le _ _).trans (add_le_add (g 0) ((b 0).cost h a))
  have y : |U 1 .v u| ≤ s.ref l u^2 + s.ref l u^2/16 :=
    (abs_add_le _ _).trans (add_le_add (g 1) ((b 1).cost h a))
  linarith only [x,y,mag_le U u,sq_nonneg (s.ref l u)]

theorem vertical (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    |s.period l E u 2| ≤ s.ref l u^2/16 := by
  simpa [period,field,initial] using (b 2).cost h a

theorem size_estimate (p : Period) : horizontal p ≤ magnitude p ∧
    magnitude p ≤ horizontal p + |p 2| := by
  have z : 0 ≤ horizontal p := Real.sqrt_nonneg _
  unfold magnitude
  constructor
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [sq_abs (p 2),mul_nonneg z (abs_nonneg (p 2))]⟩

theorem size_lower (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    s.ref l u ^ 2 / 4 ≤ magnitude (s.period l E u) :=
  (horizontal_lower h a b).trans (size_estimate _).1

theorem size_upper (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    magnitude (s.period l E u) ≤ 4*s.ref l u ^ 2 := by
  linarith only [(size_estimate (s.period l E u)).2,horizontal_upper h a b,vertical h a b,
    sq_nonneg (s.ref l u)]

theorem size_pos (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    0 < magnitude (s.period l E u) :=
  (by have := ref_pos h a; positivity : 0 < s.ref l u ^ 2 / 4).trans_le (size_lower h a b)

theorem in_band (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    |s.period l E u 2 / magnitude (s.period l E u)| ≤ 1/2 := by
  rw [abs_div,abs_of_pos (size_pos h a b),div_le_iff₀ (size_pos h a b)]
  linarith only [vertical h a b,size_lower h a b,sq_nonneg (s.ref l u)]

theorem comparable (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    s.ref l u / 2 ≤ s.actual l E u ∧ s.actual l E u ≤ 2*s.ref l u := by
  have := ref_pos h a
  unfold actual
  exact ⟨Real.le_sqrt_of_sq_le (by linarith only [size_lower h a b]),
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [size_upper h a b]⟩⟩

theorem actual_pos (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    0 < s.actual l E u := Real.sqrt_pos.mpr (size_pos h a b)

theorem collapse (s : Setup) (a : 0 < l) (b : E ∈ s.ball l) {c : ℝ} (e : s.pattern.atEvent c) :
    Tendsto (fun t => s.actual l E (t,c)) (𝓝[<] s.p.T) (𝓝 0) := by
  have i : ∀ᶠ t in 𝓝[<] s.p.T, (t,c) ∈ s.domain := Ico_mem_nhdsLT s.time
  have t := (s.core_limit a e).const_mul 2
  rw [mul_zero] at t
  exact squeeze_zero' (i.mono fun _ h => (actual_pos h a b).le)
    (i.mono fun _ h => (comparable h a b).2) t

end Setup

end Ricci5.Kummer.Main
