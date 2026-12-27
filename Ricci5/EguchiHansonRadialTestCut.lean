import Ricci5.KummerRadialProfile

/-! Derivative bounds and two-shell support of the radial prototype
used in the moving-cap test. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.EguchiHanson.AngularForms.RadialTest
open Ricci5.Kummer.Radial
variable {a r R : ℝ}

def cut (R r : ℝ) := cutoff (2*r/R)
def cutD (R r : ℝ) := deriv cutoff (2*r/R)*(2/R)
def cutDD (R r : ℝ) := deriv (deriv cutoff) (2*r/R)*(2/R)^2

theorem cutoff_two : ContDiff ℝ 2 cutoff := cutoff_smooth.of_le (WithTop.coe_le_coe.mpr le_top)

theorem cut_deriv (R r : ℝ) : HasDerivAt (cut R) (cutD R r) r := by
  have d : HasDerivAt (fun s => 2*s/R) (2/R) r := by
    simpa using! (((hasDerivAt_id' r).const_mul 2).div_const R)
  exact ((cutoff_two.differentiable (by norm_num) _).hasDerivAt).comp r d

theorem cutD_deriv (R r : ℝ) : HasDerivAt (cutD R) (cutDD R r) r := by
  have d : HasDerivAt (fun s => 2*s/R) (2/R) r := by
    simpa using! (((hasDerivAt_id' r).const_mul 2).div_const R)
  have p := ((cutoff_two.differentiable_deriv_two _).hasDerivAt.comp r d).mul_const (2/R)
  unfold cutD cutDD
  rw [sq,← mul_assoc]
  exact p

theorem derivatives_off {t : ℝ} (h : t<1 ∨ 2<t) :
    deriv cutoff t=0 ∧ deriv (deriv cutoff) t=0 := by
  have e : deriv cutoff=ᶠ[𝓝 t] fun _ => 0 := by
    rcases h with h|h
    · exact (gt_mem_nhds h).mono fun _ h => deriv_cutoff_inner h
    · exact (lt_mem_nhds h).mono fun _ h => deriv_cutoff_outer h
  exact ⟨e.eq_of_nhds,by rw [e.deriv_eq]; simp⟩

theorem derivatives_bounded :
    ∃ M : ℝ, 0≤M ∧ ∀ t, |deriv cutoff t|≤M ∧ |deriv (deriv cutoff) t|≤M := by
  let f := fun t => |deriv cutoff t|+|deriv (deriv cutoff) t|
  have d : ContDiff ℝ 1 (deriv cutoff) := ContDiff.deriv' (by simpa using! cutoff_two)
  have cf : Continuous f := d.continuous.abs.add (d.continuous_deriv le_rfl).abs
  obtain ⟨x,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num :
    (1:ℝ)≤2)) cf.continuousOn
  have p : 0≤f x := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨_,p,fun t => ?_⟩
  by_cases h : t∈Icc (1:ℝ) 2
  · have m : f t≤f x := hmax h
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans m,
      (le_add_of_nonneg_left (abs_nonneg _)).trans m⟩
  simp only [mem_Icc,not_and_or,not_le] at h
  rw [(derivatives_off h).1,(derivatives_off h).2,abs_zero]
  exact ⟨p,p⟩

theorem dyadic_cover (ha : 0<a) (sep : 2*a≤R) :
    ∃ j : ℕ, ∀ r∈Icc (R/2) R, r∈Ico (a*2^j) (a*2^(j+1)) ∪ Ico (a*2^(j+1)) (a*2^(j+2)) := by
  obtain ⟨j,h,k⟩ := exists_nat_pow_near ((one_le_div ha).mpr
    (show a≤R/2 by linarith)) (by norm_num : (1:ℝ)<2)
  rw [le_div_iff₀ ha] at h
  rw [div_lt_iff₀ ha] at k
  refine ⟨j,fun r hr => ?_⟩
  rcases lt_or_ge r (a*2^(j+1)) with p|p
  · exact Or.inl ⟨by rw [mul_comm]; exact h.trans hr.1,p⟩
  · refine Or.inr ⟨p,hr.2.trans_lt ?_⟩
    rw [pow_succ _ (j+1)]
    linarith

end Ricci5.EguchiHanson.AngularForms.RadialTest
