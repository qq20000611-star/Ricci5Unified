import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! A parabolic Taylor remainder from two one-dimensional mean value
estimates. A time derivative advances the spatial heat jet by two orders. -/

noncomputable section
open Set
namespace Ricci5.CircleHeat

structure CaloricJets where
  val : ℕ → ℝ → ℝ → ℝ
  continuous : ∀ j, Continuous (fun p : ℝ × ℝ => val j p.1 p.2)
  space : ∀ j s z, HasDerivAt (val j s) (val (j+1) s z) z
  time : ∀ j s z, HasDerivAt (fun u => val j u z) (val (j+2) s z) s

namespace CaloricJets

def shift (F : CaloricJets) (b : ℕ) : CaloricJets where
  val j := F.val (b+j)
  continuous j := F.continuous (b+j)
  space j s z := F.space (b+j) s z
  time j s z := F.time (b+j) s z

private def BoxBound (F : CaloricJets) (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r s x : ℝ, 0 < r → r ≤ 1 → |s| ≤ r^2 → |x| ≤ r →
    |F.val 0 s x| ≤ C*r^d

private theorem bounded_box (F : CaloricJets) : BoxBound F 0 := by
  let I := Icc (-1:ℝ) 1
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).bddAbove_image
    (F.continuous 0).abs.continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro r s x hr hr1 hs hx
  have hsq : r^2 ≤ 1 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hp : (s,x) ∈ I ×ˢ I := ⟨abs_le.mp (hs.trans hsq), abs_le.mp (hx.trans hr1)⟩
  simpa only [pow_zero, mul_one] using (hC (mem_image_of_mem _ hp)).trans (le_max_right 0 C)

private theorem variation {f f' : ℝ → ℝ} {R y C : ℝ} (hR : 0 ≤ R) (hy : |y| ≤ R)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |x| ≤ R → |f' x| ≤ C) :
    |f y - f 0| ≤ C*|y| := by
  have h0 : (0:ℝ) ∈ Icc (-R) R := abs_le.mp (by simpa using hR)
  have h := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hb x (abs_le.mpr hx)) h0 (abs_le.mp hy)
  simpa only [Real.norm_eq_abs, sub_zero] using h

private theorem step {F : CaloricJets} (n m : ℕ) (hm : n+1 ≤ m+2)
    (h0 : F.val 0 0 0 = 0) (hx : BoxBound (F.shift 1) n) (ht : BoxBound (F.shift 2) m) :
    BoxBound F (n+1) := by
  obtain ⟨A,hA,ha⟩ := hx
  obtain ⟨B,hB,hb⟩ := ht
  refine ⟨A+B, add_nonneg hA hB, ?_⟩
  intro r s x hr hr1 hs hxr
  have hsp := variation hr.le hxr (F.space 0 0)
    (fun v hv => ha r 0 v hr hr1 (by simpa using sq_nonneg r) hv)
  have htm := variation (sq_nonneg r) hs (fun u => F.time 0 u x)
    (fun u hu => hb r u x hr hr1 hu hxr)
  rw [h0, sub_zero] at hsp
  have hm' : r^(m+2) ≤ r^(n+1) := pow_le_pow_of_le_one hr.le hr1 hm
  calc
    |F.val 0 s x| ≤ |F.val 0 s x - F.val 0 0 x| + |F.val 0 0 x| := by
      simpa using abs_add_le (F.val 0 s x - F.val 0 0 x) (F.val 0 0 x)
    _ ≤ B*r^m*(r^2) + A*r^n*r := by
      apply add_le_add
      · exact htm.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hB (pow_nonneg hr.le _)))
      · exact hsp.trans (mul_le_mul_of_nonneg_left hxr (mul_nonneg hA (pow_nonneg hr.le _)))
    _ = B*r^(m+2) + A*r^(n+1) := by ring
    _ ≤ (A+B)*r^(n+1) := by rw [add_mul, add_comm (A*_)]; gcongr

/-- Vanishing spatial derivatives of orders strictly below d force an O(r^d)
bound for the solution on the entire parabolic box, including its time face. -/
theorem vanishing_bound (d : ℕ) (F : CaloricJets) (zero : ∀ j < d, F.val j 0 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s x : ℝ, 0 < r → r ≤ 1 → |s| ≤ r^2 → |x| ≤ r →
      |F.val 0 s x| ≤ C*r^d := by
  change BoxBound F d
  induction d using Nat.twoStepInduction generalizing F with
  | zero => exact bounded_box F
  | one =>
    exact step 0 0 (by decide) (zero 0 (by decide)) (bounded_box _) (bounded_box _)
  | more d ih₀ ih₁ =>
    exact step (d+1) d (by omega) (zero 0 (by omega))
      (ih₁ (F.shift 1) (fun j hj => zero (1+j) (by omega)))
      (ih₀ (F.shift 2) (fun j hj => zero (2+j) (by omega)))

end CaloricJets
end Ricci5.CircleHeat
