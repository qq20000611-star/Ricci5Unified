import Ricci5.KummerKatoEnergy

/-! # Uniform bound for the moving radial-symbol term on the dyadic support -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm EguchiHanson.Link
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

theorem Static.radial (p : Static H C) (m : y ∈ regularBox 1) :
    radialSq 1 H y ≤ C/y.1^2 := by
  refine le_trans ?_ (p.decay _ m)
  have h : 1 < y.1 := m.1
  have e : (radialLength 1 y.1)⁻¹^2 ≤ 1 := by
    rw [radial_inverse one_pos h,Real.sq_sqrt (profile_pos one_pos h).le,profile]
    exact sub_le_self _ (by positivity)
  refine le_trans ?_ (Finset.single_le_sum (f:=fun i =>
    colDot (H (coords y)) (H (coords y)) i i) (fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ 0))
  unfold radialSq dotProduct radialSymbol colDot
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq,← sq,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) e

theorem edge_zero (h : y.1 < unit n ∨ 2*unit n < y.1) : exhaustSlope n y = 0 := by
  have s := unit_pos n
  unfold exhaustSlope
  rcases h with h|h
  · rw [deriv_cutoff_inner ((div_lt_one s).mpr h),zero_div]
  rw [deriv_cutoff_outer ((lt_div_iff₀ s).mpr h),zero_div]

theorem Static.shell (p : Static H C) (m : y ∈ regularBox 1)
    (b : ∀ t, |deriv cutoff t| ≤ M) (n : ℕ) :
    radialCost H n y ≤ (M^2*C)*Kato.shell n y := by
  have c := p.constant
  have e := shell_nonneg n y
  by_cases j : y.1 < unit n ∨ 2*unit n < y.1
  · simp only [radialCost,edge_zero j,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul]
    positivity
  push Not at j
  have q := unit_pos n
  have l : y ∈ region n := ⟨⟨q.trans_le j.1,by linarith [j.2]⟩,mem_univ _⟩
  rw [Kato.shell,Set.indicator_of_mem l,radialCost]
  have u : exhaustSlope n y^2 ≤ (M/unit n)^2 := by
    rw [← sq_abs,exhaustSlope,abs_div,abs_of_pos q]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (b _) q.le) 2
  refine (mul_le_mul_of_nonneg_left (p.radial m) (sq_nonneg _)).trans ?_
  refine (mul_le_mul u (div_le_div_of_nonneg_left c (by positivity)
    (pow_le_pow_left₀ q.le j.1 2)) (by positivity) (by positivity)).trans_eq ?_
  field_simp

end Ricci5.Kato
