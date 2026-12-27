import Ricci5.Shells
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Comparison of the four reference Ricci terms of the gluing argument
with the shell envelope. The two scale ranges overlap. No lower or upper
bound on the cutoff derivatives is obtained here. -/

noncomputable section
open Filter Topology
namespace Ricci5

/-- a^u L^v s^w, with real exponents. -/
def capMonomial (a L s u v w : ℝ) : ℝ := a^u * L^v * s^w

private theorem capMonomial_mul {a L s : ℝ} (ha : 0 < a) (hL : 0 < L) (hs : 0 < s)
    (u v w u' v' w' : ℝ) :
    capMonomial a L s (u+u') (v+v') (w+w') =
      capMonomial a L s u v w * capMonomial a L s u' v' w' := by
  simp only [capMonomial, Real.rpow_add ha, Real.rpow_add hL, Real.rpow_add hs]
  ring

private theorem envelope_monomial {a L s : ℝ} (hL : 0 < L) :
    capMonomial a L s 2 (-2) (-(12/5)) = capEnvelope a L s := by
  simp [capMonomial, capEnvelope, Real.rpow_neg hL.le, div_eq_mul_inv]

private theorem compare_at_scale {a L s θ u v w : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hL1 : L ≤ 1) (hs : 0 < s) (hv : 0 ≤ v)
    (hcut : s^w ≤ (a^θ)^w) :
    capMonomial a L s (2+u) (-2+v) (-(12/5)+w) ≤ capEnvelope a L s * a^(u+θ*w) := by
  rw [capMonomial_mul ha hL hs, envelope_monomial hL]
  apply mul_le_mul_of_nonneg_left _ (by unfold capEnvelope; positivity)
  rw [Real.rpow_add ha, Real.rpow_mul ha.le]
  unfold capMonomial
  calc
    _ ≤ a^u * 1 * (a^θ)^w :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_one hL.le hL1 hv) (Real.rpow_nonneg ha.le _))
        hcut (Real.rpow_nonneg hs.le _) (by positivity)
    _ = _ := by ring

theorem interior_ricci_gain {a L s : ℝ} (ha : 0 < a) (hL : 0 < L) (hL1 : L ≤ 1)
    (hs : 0 < s) (hcut : s ≤ a ^ (2/5:ℝ)) :
    capMonomial a L s (9/5) (-2) (-(9/5)) ≤ capEnvelope a L s * a^(1/25:ℝ) := by
  have h := compare_at_scale (u := -(1/5)) (v := 0) ha hL hL1 hs le_rfl
    (Real.rpow_le_rpow hs.le hcut (by norm_num : 0 ≤ (3/5:ℝ)))
  norm_num at h ⊢
  exact h

theorem taper_ricci_gains {a L s : ℝ} (ha : 0 < a) (hL : 0 < L) (hL1 : L ≤ 1)
    (hs : 0 < s) (hcut : a ^ (1/2:ℝ) ≤ s) :
    capMonomial a L s 4 0 (-6) ≤ capEnvelope a L s * a^(1/5:ℝ) ∧
    capMonomial a L s (117/32) 0 (-(13/4)) ≤ capEnvelope a L s * a^(197/160:ℝ) ∧
    capMonomial a L s (14/5) (-1) (-(19/5)) ≤ capEnvelope a L s * a^(1/10:ℝ) := by
  have cut {w : ℝ} (hw : w ≤ 0) := Real.rpow_le_rpow_of_nonpos
    (Real.rpow_pos_of_pos ha (1/2:ℝ)) hcut hw
  have h₁ := compare_at_scale (u := 2) (v := 2) ha hL hL1 hs (by norm_num)
    (cut (by norm_num : -(18/5:ℝ) ≤ 0))
  have h₂ := compare_at_scale (u := 53/32) (v := 2) ha hL hL1 hs (by norm_num)
    (cut (by norm_num : -(17/20:ℝ) ≤ 0))
  have h₃ := compare_at_scale (u := 4/5) (v := 1) ha hL hL1 hs (by norm_num)
    (cut (by norm_num : -(7/5:ℝ) ≤ 0))
  norm_num at h₁ h₂ h₃ ⊢
  exact ⟨h₁,h₂,h₃⟩

/-- The perturbation term E is present everywhere. The reference interior
term and the three terms differentiated through the cutoff can coexist. -/
def annularRicciBound (a L s : ℝ) : ℝ := 1 + capEnvelope a L s +
  (if s ≤ a^(2/5:ℝ) then capMonomial a L s (9/5) (-2) (-(9/5)) else 0) +
  (if a^(1/2:ℝ) ≤ s then capMonomial a L s 4 0 (-6) +
    capMonomial a L s (117/32) 0 (-(13/4)) + capMonomial a L s (14/5) (-1) (-(19/5)) else 0)

theorem annularRicciBound_le {a L b s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hL : 0 < L)
    (hL1 : L ≤ 1) (hb : 0 < b) (hbs : b ≤ s) :
    annularRicciBound a L s ≤ 5*(1+capEnvelope a L b) := by
  have hs := hb.trans_le hbs
  have hE : 0 ≤ capEnvelope a L s := by unfold capEnvelope; positivity
  have hgain {d : ℝ} (hd : 0 ≤ d) : capEnvelope a L s * a^d ≤ capEnvelope a L s :=
    mul_le_of_le_one_right hE (Real.rpow_le_one ha.le ha1 hd)
  have hbase : capEnvelope a L s ≤ capEnvelope a L b := by
    unfold capEnvelope
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb hbs (by norm_num)) (by positivity)
  have hi : (if s ≤ a^(2/5:ℝ) then capMonomial a L s (9/5) (-2) (-(9/5)) else 0) ≤
      capEnvelope a L s := by
    split_ifs with ht
    · exact (interior_ricci_gain ha hL hL1 hs ht).trans (hgain (by norm_num))
    · exact hE
  unfold annularRicciBound
  split_ifs with h₁ h₂ h₃
  all_goals simp_all only [if_true, if_false, add_zero]
  all_goals first
    | have ht := taper_ricci_gains ha hL hL1 hs (by assumption)
      linarith [ht.1.trans (hgain (by norm_num)), ht.2.1.trans (hgain (by norm_num)),
        ht.2.2.trans (hgain (by norm_num))]
    | linarith

theorem envelope_at_comparable_radius {a L b s D : ℝ} (hD : 0 < D) (hb : 0 < b)
    (hs : 0 < s) (hcomp : b ≤ D*s) :
    capEnvelope a L s ≤ D ^ (12/5:ℝ) * capEnvelope a L b := by
  have hp := Real.rpow_le_rpow hb.le hcomp (by norm_num : 0 ≤ (12/5:ℝ))
  rw [Real.mul_rpow hD.le hs.le] at hp
  have hr : s ^ (-(12/5):ℝ) ≤ D ^ (12/5:ℝ) * b ^ (-(12/5):ℝ) := by
    rw [Real.rpow_neg hs.le, Real.rpow_neg hb.le, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hb _), one_mul]
    exact hp
  unfold capEnvelope
  calc
    _ ≤ a^2/L^2 * (D ^ (12/5:ℝ) * b ^ (-(12/5):ℝ)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

/-- The manuscript cuts off between a^(49/100) and a^(46/100). Fixed
multiplicative comparability constants fit in the wider analysis ranges
for sufficiently small a. -/
theorem cutoff_ranges {c C : ℝ} (hc : 0 < c) :
    ∀ᶠ a in nhdsWithin (0:ℝ) (Set.Ioi 0),
      C*a^(46/100:ℝ) ≤ a^(2/5:ℝ) ∧ a^(1/2:ℝ) ≤ c*a^(49/100:ℝ) := by
  have hp {w : ℝ} (hw : 0 < w) :
      Filter.Tendsto (fun a : ℝ => a^w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Real.zero_rpow hw.ne'] using
      ((Real.continuous_rpow_const hw.le).continuousWithinAt (x := (0:ℝ)) (s := Set.Ioi 0)).tendsto
  have hC : Filter.Tendsto (fun a : ℝ => C*a^(3/50:ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (hp (by norm_num : 0 < (3/50:ℝ))).const_mul C
  filter_upwards [self_mem_nhdsWithin, hC.eventually_lt_const zero_lt_one,
    (hp (by norm_num : 0 < (1/100:ℝ))).eventually_lt_const hc] with a ha h₁ h₂
  have ha' : 0 < a := ha
  constructor
  · rw [show (46/100:ℝ) = 3/50+2/5 by norm_num, Real.rpow_add ha', ← mul_assoc]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ha'.le _) h₁.le
  · rw [show (1/2:ℝ) = 1/100+49/100 by norm_num, Real.rpow_add ha']
    exact mul_le_mul_of_nonneg_right h₂.le (Real.rpow_nonneg ha'.le _)

end Ricci5
