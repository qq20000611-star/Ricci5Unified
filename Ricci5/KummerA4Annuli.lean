import Ricci5.KummerA5InnerDerivative

/-! # Positivity in the parabolic annuli from the two horizontal directions -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern} {c x D η : ℝ} {u : Point}

theorem dir_horizontal (a : b.atEvent c) (p : Params) :
    ∃ η m : ℝ, 0 < η ∧ 0 < m ∧ ∀ y : ℝ, |y| ≤ 1 → 1-y^2 ≤ η →
      m ≤ direction p b c 0 y := by
  let m := b.lead c p.n / 2
  have i : 0 < m := half_pos (a.positive p.m)
  let S := Icc (-1:ℝ) 1 ∩ {y | direction p b c 0 y ≤ m}
  have v : IsCompact S := isCompact_Icc.inter_right (isClosed_le (dir_cont _ _ _ _) continuous_const)
  by_cases k : S.Nonempty
  · obtain ⟨x,h,t⟩ := v.exists_isMinOn k
      (show Continuous (fun y : ℝ => 1-y^2) by fun_prop).continuousOn
    have l : 0 < 1-x^2 := by
      have e : x^2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr h.1) 2
      refine sub_pos.mpr (e.lt_of_ne fun f => ?_)
      have g : direction p b c 0 x ≤ m := h.2
      rw [dir_even p b c f] at g
      unfold m at *; linarith
    refine ⟨_,m,half_pos l,i,fun y s w => le_of_not_gt fun j => ?_⟩
    have d : 1-x^2 ≤ 1-y^2 := t (show y ∈ S from ⟨abs_le.mp s,j.le⟩)
    linarith
  exact ⟨1,m,zero_lt_one,i,fun y s _ => le_of_not_gt fun j => k ⟨y,abs_le.mp s,j.le⟩⟩

theorem annulus_angle (a : u ∈ p.strip) (d : 0 < D) (i : 1 ≤ η*D^2)
    (l : D*par p u.1 ≤ |u.2-c|) {s : ℝ}
    (g : p.T-u.1 = p.ρ c u ^ 2*s) (t : u.1 < p.T) : s ≤ η := by
  have b : 0 ≤ η := nonneg_of_mul_nonneg_left (zero_le_one.trans i) (by positivity)
  have e := pow_le_pow_left₀ (mul_nonneg d.le (par_pos t).le) (l.trans (Params.dx _ a)) 2
  rw [mul_pow,par_sq t.le] at e
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (p.ρ_pos c t))
  rw [←g,mul_comm]
  exact (le_mul_of_one_le_left (sub_pos.mpr t).le i).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left e b))

theorem annuli (a : b.atEvent c) (p : Params) (M : ℝ) :
    ∃ R D m : ℝ, 0 < R ∧ 0 < D ∧ 0 < m ∧ ∀ e : Errors p b, ‖e‖ ≤ M →
      ∀ u ∈ p.strip, u.1 < p.T → p.ρ c u ≤ R → D*par p u.1 ≤ |u.2-c| →
        m * p.ρ c u ^ p.n ≤ corePair e 0 .v u := by
  obtain ⟨η,m,v,i,f⟩ := dir_horizontal a p
  obtain ⟨R,h,k⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (direction_estimate a p M 0 (half_pos i))
  let D := Real.sqrt η⁻¹
  have d : 0 < D := by unfold D; positivity
  have l : 1 ≤ η*D^2 := by rw [show D^2 = η⁻¹ from Real.sq_sqrt (by positivity),
    mul_inv_cancel₀ v.ne']
  refine ⟨R,D,_,h,d,half_pos i,fun e u w s t z b' => ?_⟩
  obtain ⟨y,j,x,g⟩ := polar c s t
  have n := k (show p.ρ c w ∈ Ioc 0 R from ⟨p.ρ_pos _ t,z⟩) e u y j
  have o := f y j.le (annulus_angle s d l b' g t)
  rw [view_value,Params.d_zero,x] at n
  exact (le_div_iff₀ (pow_pos (p.ρ_pos _ t) _)).mp (by linarith [(abs_lt.mp n).1])

end Ricci5.Kummer.Terminal
