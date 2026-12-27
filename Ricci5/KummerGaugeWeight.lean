import Ricci5.KummerBackgroundFredholm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The two powers in the B2 gauge source, line 573. The comparison
goes through the exponent 3 and is uniform across ν = 1/4. The
pointwise bound does not by itself control the Hölder tests. -/
noncomputable section
open Set
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric

namespace GaugeWeight

def radiusAt (a : ℝ) (y : Resolved) := (fourth a y) ^ (1/4 : ℝ)

theorem radius_pow {a : ℝ} (ha : 0 < a) (y : Resolved) (ν : ℝ) :
    radiusAt a y ^ ν = (fourth a y) ^ (ν/4) := by
  rw [radiusAt,← Real.rpow_mul (fourth_pos ha y).le,one_div,inv_mul_eq_div]

theorem radius_lower {a : ℝ} (ha : 0 < a) (y : Resolved) : a ≤ radiusAt a y := by
  have h : a^4 ≤ fourth a y := le_add_of_nonneg_right (sq_nonneg _)
  have e := Real.rpow_le_rpow (pow_nonneg ha.le 4) h (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast_mul ha.le] at e
  norm_num at e
  exact e

/-- A common bound obtained from the radius of the fixed compact surface. -/
theorem radius_upper :
    ∃ D : ℝ, 0 < D ∧ ∀ {a : ℝ}, 0 < a → a ≤ 1 → ∀ y, radiusAt a y ≤ D := by
  have hc : Continuous (radiusAt 1) :=
    (fourth_continuous 1).rpow_const (fun _ => Or.inr (by norm_num))
  obtain ⟨m,hm⟩ := (isCompact_range hc).bddAbove
  refine ⟨max m 1,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩
  intro a ha hu y
  refine le_trans ?_ ((hm (mem_range_self y)).trans (le_max_left _ _))
  have h : fourth a y ≤ fourth 1 y := add_le_add (pow_le_pow_left₀ ha.le hu 4) le_rfl
  exact Real.rpow_le_rpow (fourth_pos ha y).le h (by norm_num)

def profile (a s : ℝ) := ((a/s)^4 + a^(117/32 : ℝ) / s^(5/4 : ℝ)) / s

theorem profile_bound {a s D ν : ℝ} (ha : 0 < a) (hu : a ≤ 1)
    (hl : a ≤ s) (hd : s ≤ D) (hi : ν < 2) :
    s^(ν+2) * profile a s ≤ (1 + D^(7/4 : ℝ)) * a^(ν+1) := by
  have hs := ha.trans_le hl
  have ht := div_pos ha hs
  have ht1 := (div_le_one hs).mpr hl
  have pow (n : ℕ) (hn : ν+1 ≤ (n:ℝ)) : (a/s)^n ≤ (a/s)^(ν+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 hn
  have ac : a^(117/32 : ℝ) ≤ a^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ha hu (by norm_num)
  have sp : s^(7/4 : ℝ)*s^(5/4 : ℝ) = s^3 := by
    rw [← Real.rpow_add hs,← Real.rpow_natCast]
    norm_num
  have small : a^(117/32 : ℝ)/s^(5/4 : ℝ) ≤ D^(7/4 : ℝ) * (a/s)^(ν+1) := by
    calc
      _ ≤ a^3/s^(5/4 : ℝ) := div_le_div_of_nonneg_right ac (by positivity)
      _ = s^(7/4 : ℝ) * (a/s)^3 := by
        rw [div_pow,← sp]
        field_simp
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hs.le hd (by norm_num))
        (pow 3 (by push_cast; linarith)) (by positivity) (Real.rpow_nonneg (hs.le.trans hd) _)
  have e : s^(ν+2) = s^(ν+1)*s := by
    rw [show ν+2=ν+1+1 by ring,Real.rpow_add_one hs.ne']
  rw [profile,e,mul_assoc,mul_div_cancel₀ _ hs.ne']
  calc
    _ ≤ s^(ν+1) * ((a/s)^(ν+1) + D^(7/4 : ℝ) * (a/s)^(ν+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add (pow 4 (by push_cast; linarith)) small) (by positivity)
    _ = _ := by
      rw [Real.div_rpow ha.le hs.le]
      field_simp


/-- The first input is the pointwise profile from B2. The second is
the separate normalized Hölder bound needed in the blow-up proof. -/
structure Source (P : BackgroundScale) (ν α A : ℝ) (f : Covector P) : Prop where
  nonneg : 0 ≤ A
  value : ∀ y, Physical.length P.energy (readForm f) y ≤ A * profile P.a (radiusAt P.a y)
  charts : SourceCharts P ν α (readForm f) (A * P.a^(ν+1))

theorem source_bound {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : BackgroundScale), P.a ≤ 1 →
      ∀ {A : ℝ} {f : Covector P}, Source P ν α A f →
        sourceSize P lo ha hb (read_smooth f) ≤ K * (A * P.a^(ν+1)) := by
  obtain ⟨D,hD,H⟩ := radius_upper
  let K := 1 + D^(7/4 : ℝ)
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,one_pos.trans_le hk,?_⟩
  intro P hu A f hf
  have nn := mul_nonneg hf.nonneg (Real.rpow_nonneg P.ha.le (ν+1))
  have hK := le_mul_of_one_le_left nn hk
  have pos := nn.trans hK
  apply (sourceSize_iff lo ha hb (read_smooth f)).mpr
  refine ⟨pos,(weight_iff P (ν+2) _ pos).mp ?_,ForcingBound.mono hf.charts hK⟩
  intro y
  let s := radiusAt P.a y
  have hs : 0 < s := P.ha.trans_le (radius_lower P.ha y)
  change (fourth P.a y)^((ν+2)/4) * Physical.length P.energy (readForm f) y ≤ _
  rw [← radius_pow P.ha]
  calc
    _ ≤ s^(ν+2) * (A * profile P.a s) :=
      mul_le_mul_of_nonneg_left (hf.value y) (Real.rpow_nonneg hs.le _)
    _ = A * (s^(ν+2) * profile P.a s) := mul_left_comm _ _ _
    _ ≤ A * (K * P.a^(ν+1)) := mul_le_mul_of_nonneg_left
      (profile_bound P.ha hu (radius_lower P.ha y) (H P.ha hu y) hi) hf.nonneg
    _ = _ := mul_left_comm _ _ _

end GaugeWeight
end Ricci5.Kummer.RealGeometry
