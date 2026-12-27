import Ricci5.KummerA3Scales

/-! # Slow logarithmic variation along an axial space-time segment -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
namespace LogScale
variable {f ℓ : ℝ → ℝ} {C b q : ℝ}

/-- The segment is parametrized by [0,1]. Its spatial and temporal
    displacements are O(b) and O(b²), respectively. -/
def rate (C r : ℝ) := C * (r + r^2)

structure Path (ℓ f : ℝ → ℝ) (C b : ℝ) : Prop where
  pos : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t
  cont : ContinuousOn f (Icc 0 1)
  slow : ∀ t ∈ Ioo (0:ℝ) 1, ∃ d : ℝ,
    HasDerivAt (fun t => Real.log (f t)) d t ∧ |d| ≤ rate C (b / ℓ t)

theorem rate_le (hc : 0 ≤ C) {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ q) : rate C r ≤ rate C q :=
  mul_le_mul_of_nonneg_left (add_le_add hle (pow_le_pow_left₀ hr hle _)) hc

theorem Path.bound (h : Path ℓ f C b) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hp : 0 < ℓ 0) (hq : b / ℓ 0 ≤ q) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)
    (length : ∀ t ∈ Ioo (0:ℝ) s, ℓ 0 / 2 ≤ ℓ t) :
    |Real.log (f s) - Real.log (f 0)| ≤ rate C (2*q) := by
  have sub : Icc (0:ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc_right hs.2
  have log : ContinuousOn (fun t => Real.log (f t)) (Icc 0 s) :=
    (h.cont.mono sub).log fun t ht => (h.pos t (sub ht)).ne'
  choose! d hd he using h.slow
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope _ d hs.1 log
    (fun t ht => hd t (Ioo_subset_Ioo_right hs.2 ht))
  have pl := (half_pos hp).trans_le (length t ht)
  have le : b / ℓ t ≤ 2*q := by
    calc
      _ ≤ b / (ℓ 0 / 2) := div_le_div_of_nonneg_left hb (half_pos hp) (length t ht)
      _ = 2 * (b / ℓ 0) := by ring
      _ ≤ _ := by gcongr
  have e := (he t (Ioo_subset_Ioo_right hs.2 ht)).trans
    (rate_le hc (div_nonneg hb pl.le) le)
  rw [sub_zero] at eq
  rw [← (eq_div_iff hs.1.ne').mp eq,abs_mul,abs_of_pos hs.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans e

end LogScale

end Ricci5.Kummer.MovingCap
