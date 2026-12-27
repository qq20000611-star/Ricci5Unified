import Ricci5.KummerA4Cosine

/-! # A periodic gauge comparable to either lifted parabolic radius -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

def σ (p : Params) (z : ℝ) (u : Point) := Real.sqrt (q z u.2 ^ 2 + (p.T-u.1))
def scale (p : Params) (z r : ℝ) (u : Point) := r * (q z u.2 ^ 2 + (p.T-u.1))

theorem σ_sq (z : ℝ) (a : u ∈ p.strip) :
    σ p z u ^ 2 = q z u.2 ^ 2 + (p.T-u.1) :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sub_nonneg.mpr a.2))

theorem σ_nn (p : Params) (z : ℝ) (u : Point) : 0 ≤ σ p z u := Real.sqrt_nonneg _

theorem par_le (p : Params) (z : ℝ) (u : Point) : par p u.1 ≤ σ p z u :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem σ_pos (z : ℝ) (h : u.1 < p.T) : 0 < σ p z u :=
  (par_pos h).trans_le (par_le _ _ _)

theorem σ_le (p : Params) (a : (Pattern.pair z hz).atEvent c) (u : Point) :
    σ p z u ≤ p.ρ c u := by
  apply Real.sqrt_le_sqrt
  exact add_le_add (sq_le_sq.mpr (q_le a _)) le_rfl

theorem σ_bound (z : ℝ) (a : u ∈ p.strip) (h : par p u.1 ≤ 1) : σ p z u ≤ 3 := by
  have i := pow_le_pow_left₀ (abs_nonneg _) (q_bound z u.2) 2
  rw [sq_abs] at i
  rw [←sq_le_sq₀ (σ_nn _ _ _) (by norm_num),σ_sq z a,←par_sq a.2]
  nlinarith [show 0 ≤ par p u.1 from Real.sqrt_nonneg _]

theorem q_small (a : (Pattern.pair z hz).atEvent c) :
    ∃ r m : ℝ, 0 < r ∧ 0 < m ∧ m ≤ 1 ∧ ∀ x, |x-c| ≤ r → m*|x-c| ≤ |q z x| := by
  have s : -Real.sin c ≠ 0 := by simpa [Pattern.lead] using a.nonzero 1
  let m := |-Real.sin c| / 2
  have b : 0 < m := half_pos (abs_pos.mpr s)
  obtain ⟨d,h,v⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun x => -Real.sin x) c by fun_prop) _ b
  refine ⟨_,m,half_pos h,b,by unfold m; rw [abs_neg]; linarith [Real.abs_sin_le_one c],?_⟩
  intro x j
  have l : ∀ y ∈ uIcc c x, |-Real.sin y - -Real.sin c| ≤ m := by
    intro y k
    have f := in_segment.mp (uIcc_subset_Icc (self_segment c (half_pos h).le)
      (in_segment.mpr j) k)
    simpa only [Real.dist_eq] using (v (x:=y) (by rw [Real.dist_eq]; linarith)).le
  have e := affine_error Real.hasDerivAt_cos l
  have i := abs_sub (Real.cos x-Real.cos c) (Real.cos x-Real.cos c- -Real.sin c*(x-c))
  rw [sub_sub_cancel,abs_mul] at i
  rw [q,←a.pair_cos]; unfold m at e ⊢; linarith

theorem σ_lower (a : (Pattern.pair z hz).atEvent c) :
    ∃ r m : ℝ, 0 < r ∧ 0 < m ∧ ∀ u ∈ p.strip, |u.2-c| ≤ r → m*p.ρ c u ≤ σ p z u := by
  obtain ⟨r,m,v,k,h,l⟩ := q_small a
  refine ⟨r,m,v,k,fun u j w => ?_⟩
  rw [←sq_le_sq₀ (mul_nonneg k.le (p.ρ_nn c u)) (σ_nn _ _ _),mul_pow,σ_sq z j,
    Params.ρ_sq c j,mul_add]
  have b := pow_le_pow_left₀ (by positivity) (l _ w) 2
  rw [mul_pow,sq_abs,sq_abs] at b
  exact add_le_add b (mul_le_of_le_one_left (sub_nonneg.mpr j.2) (by nlinarith))

theorem scale_eq (z r : ℝ) (a : u ∈ p.strip) : scale p z r u = r*σ p z u^2 := by
  rw [σ_sq z a]; rfl

end Mirror

end Ricci5.Kummer.Terminal
