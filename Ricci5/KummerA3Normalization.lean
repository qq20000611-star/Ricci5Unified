import Ricci5.KummerA3Scales

/-! # Relative normalization of the injected modes in a core box -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
namespace Scales
variable {D : ℕ → Type*} {s : Scales D} {n : ℕ} {u v : D n} {r t w k : ℝ}

def injectionFactor (s : Scales D) (n : ℕ) (u : D n) (r : ℝ) :=
  ((s.a n u + r)^2 / s.ω n u r) / (s.a n u ^ 2 / s.A n u)

theorem factor (s : Scales D) (n : ℕ) (u : D n) (hr : 0 ≤ r) :
    s.injectionFactor n u r = ((s.a n u + r) / s.a n u) ^ (s.σ+2) := by
  have pa := s.pos n u
  have pl := (s.radii n u).2.2.2
  have pp : 0 < s.A n u := by unfold A; positivity
  have ps := add_pos_of_pos_of_nonneg pa hr
  rw [injectionFactor,ω,Real.rpow_add (div_pos ps pa),Real.rpow_two,←inv_div (s.a n u) (s.a n u + r),
    Real.inv_rpow (div_pos pa ps).le,inv_div,div_pow]
  field_simp

theorem injection_bound (s : Scales D) (n : ℕ) (u : D n) (hr : 0 ≤ r)
    (h : r ≤ k * s.a n u) :
    s.injectionFactor n u r ∈ Icc (0:ℝ) ((1+k) ^ (s.σ+2)) := by
  have p := s.pos n u
  rw [factor s n u hr]
  refine ⟨by positivity,Real.rpow_le_rpow (by positivity) ?_ (by linarith [s.range.1])⟩
  rw [div_le_iff₀ p]
  linarith

end Scales

end Ricci5.Kummer.MovingCap
