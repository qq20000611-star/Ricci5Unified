import Ricci5.KummerB2Rate

/-! # Physical radii and powers in the two terms of B2(i) -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {a : Ω → ℝ} {s : Ω → ι → ℝ} {ν δ : ℝ}

/-- Uniform comparisons. The constants need not be one. -/
structure Radii (a : Ω → ℝ) (s : Ω → ι → ℝ) where
  c : ℝ
  upper : ℝ
  cpos : 0 < c
  upos : 0 < upper
  pos : ∀ w, 0 < a w
  small : ∀ w, a w ≤ 1
  range : ∀ w i, s w i ∈ Icc (c*a w) upper

def exponent : ℝ := 117/32
def energy (a : Ω → ℝ) (w : Ω) := a w ^ exponent
def power (a : Ω → ℝ) (s : Ω → ι → ℝ) (δ : ℝ) (w : Ω) (i : ι) := (a w / s w i)^δ
def target (a : Ω → ℝ) (s : Ω → ι → ℝ) (ν : ℝ) := power a s (1+ν)
def profile (a : Ω → ℝ) (s : Ω → ι → ℝ) (w : Ω) (i : ι) :=
  (a w / s w i)^4 + energy a w/(s w i)^(5/4:ℝ)
def speed (a : Ω → ℝ) (s : Ω → ι → ℝ) (ν : ℝ) (w : Ω) (i : ι) :=
  a w ^ (1+ν) / s w i ^ ν

theorem AtMost.trans {b c d : Ω → ι → ℝ} (h : AtMost b c) (k : AtMost c d) : AtMost b d := by
  obtain ⟨K,z,e⟩ := h
  obtain ⟨L,y,r⟩ := k
  refine ⟨K*L,by positivity,fun w i => (e _ _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (r _ _) z

namespace Radii
variable (h : Radii a s)
include h

theorem spos (w i) : 0 < s w i := (mul_pos h.cpos (h.pos w)).trans_le (h.range w i).1
theorem epos (w) : 0 < energy a w := Real.rpow_pos_of_pos (h.pos w) _
theorem pow_pos (δ w i) : 0 < power a s δ w i :=
  Real.rpow_pos_of_pos (div_pos (h.pos _) (h.spos _ _)) _
theorem speed_pos (ν w i) : 0 < speed a s ν w i :=
  div_pos (Real.rpow_pos_of_pos (h.pos _) _) (Real.rpow_pos_of_pos (h.spos _ _) _)
theorem profile_pos (w i) : 0 < profile a s w i :=
  add_pos_of_nonneg_of_pos (by positivity)
    (div_pos (h.epos w) (Real.rpow_pos_of_pos (h.spos _ _) _))

theorem ratio (w i) : a w / s w i ≤ h.c⁻¹ := by
  rw [div_le_iff₀ (h.spos w i),← div_eq_inv_mul,le_div_iff₀' h.cpos]
  exact (h.range w i).1

theorem bounded (d : 0 ≤ δ) : ∃ C ≥ 0, ∀ w i, power a s δ w i ≤ C :=
  ⟨_,(Real.rpow_pos_of_pos (inv_pos.mpr h.cpos) δ).le,fun w i =>
    Real.rpow_le_rpow (div_pos (h.pos w) (h.spos _ _)).le (h.ratio w i) d⟩

theorem power_le (le : ν ≤ δ) : AtMost (power a s δ) (power a s ν) := by
  obtain ⟨C,c,b⟩ := h.bounded (sub_nonneg.mpr le)
  refine ⟨C,c,fun w i => ?_⟩
  rw [abs_of_pos (h.pow_pos ..),abs_of_pos (h.pow_pos ..)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (b w i) (h.pow_pos ν w i).le)
  unfold power
  rw [← Real.rpow_add (div_pos (h.pos _) (h.spos _ _)),sub_add_cancel]

theorem speed_eq (ν w i) : speed a s ν w i = s w i * target a s ν w i := by
  unfold speed target power
  rw [Real.div_rpow (h.pos _).le (h.spos _ _).le,Real.rpow_add (h.spos _ _),Real.rpow_one]
  have d := h.spos w i
  field_simp

theorem raw : AtMost (profile a s) (power a s exponent) := by
  obtain ⟨C,c,k⟩ := h.power_le (show exponent ≤ 4 by norm_num [exponent])
  have u := h.upos
  refine ⟨C+h.upper^(exponent-5/4),by positivity,fun w i => ?_⟩
  have k' := k w i
  rw [abs_of_pos (h.pow_pos ..),abs_of_pos (h.pow_pos ..),power,
    Real.rpow_ofNat] at k'
  rw [abs_of_pos (h.profile_pos ..),abs_of_pos (h.pow_pos ..),profile,add_mul]
  apply add_le_add k'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (h.spos w i).le (h.range w i).2
      (show (0:ℝ) ≤ exponent-5/4 by norm_num [exponent])) (h.pow_pos exponent w i).le)
  unfold power energy
  rw [Real.div_rpow (h.pos _).le (h.spos _ _).le,Real.rpow_sub (h.spos _ _)]
  have e := Real.rpow_pos_of_pos (h.spos w i) exponent
  apply le_of_eq
  field_simp

theorem desired (b : ν < 2) : AtMost (profile a s) (target a s ν) :=
  h.raw.trans (h.power_le (show 1+ν ≤ exponent by unfold exponent; linarith))

theorem energy_profile : AtMost (fun w (_ : ι) => energy a w) (profile a s) := by
  have k := h.upos
  refine ⟨h.upper^(5/4:ℝ),by positivity,fun w i => ?_⟩
  rw [abs_of_pos (h.epos w),abs_of_pos (h.profile_pos w i)]
  calc
    _ = s w i ^ (5/4:ℝ) * (energy a w / s w i ^ (5/4:ℝ)) :=
      (mul_div_cancel₀ _ (Real.rpow_pos_of_pos (h.spos w i) _).ne').symm
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow (h.spos _ _).le (h.range _ _).2 (by norm_num))
      (le_add_of_nonneg_left (by positivity))
      (div_nonneg (h.epos _).le (Real.rpow_pos_of_pos (h.spos _ _) _).le) (by positivity)

end Radii
end Ricci5.Kummer.AxialGauge
