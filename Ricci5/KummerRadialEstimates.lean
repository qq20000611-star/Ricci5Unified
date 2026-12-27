import Ricci5.KummerRadialProfile
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! All fixed radial derivative orders of the volume defect are controlled
with the same power of the gluing scale. No bound depends on a or S. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Radial

def normalizedDefect (u : ℝ) := deriv cutoff u/(2*u)

theorem normalizedDefect_off {u : ℝ} (hu : u<1 ∨ 2<u) : normalizedDefect u=0 := by
  rcases hu with h|h
  · simp [normalizedDefect,deriv_cutoff_inner h]
  · simp [normalizedDefect,deriv_cutoff_outer h]

theorem normalizedDefect_smooth : ContDiff ℝ (⊤ : ℕ∞) normalizedDefect := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv cutoff) := ContDiff.deriv' (by simpa using cutoff_smooth)
  apply contDiff_iff_contDiffAt.mpr
  intro u
  by_cases hu : u=0
  · subst u
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    exact (gt_mem_nhds (by norm_num : (0:ℝ)<1)).mono fun _ h => normalizedDefect_off (Or.inl h)
  · exact hd.contDiffAt.div (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero (by norm_num) hu)

private theorem zero_iterate (n : ℕ) : iteratedDeriv n (fun _ : ℝ => (0:ℝ))=fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratedDeriv_succ,ih]; ext x; simp

theorem defect_derivative_off (n : ℕ) {u : ℝ} (hu : u<1 ∨ 2<u) : iteratedDeriv n normalizedDefect u=0 := by
  have h : normalizedDefect =ᶠ[𝓝 u] fun _ => 0 := by
    rcases hu with h|h
    · exact (gt_mem_nhds h).mono fun _ hx => normalizedDefect_off (Or.inl hx)
    · exact (lt_mem_nhds h).mono fun _ hx => normalizedDefect_off (Or.inr hx)
  rw [h.iteratedDeriv_eq n,zero_iterate]

theorem defect_derivative_bound (n : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ u, |iteratedDeriv n normalizedDefect u|≤C := by
  have hc := normalizedDefect_smooth.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨x,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (1:ℝ)≤2)) hc.abs.continuousOn
  refine ⟨_,abs_nonneg (iteratedDeriv n normalizedDefect x),fun u => ?_⟩
  by_cases h : u∈Icc (1:ℝ) 2
  · exact hmax h
  · have hu : u<1 ∨ 2<u := by simpa only [mem_Icc,not_and_or,not_le] using h
    rw [defect_derivative_off n hu,abs_zero]; exact abs_nonneg _

theorem density_rescaled (a : ℝ) {S : ℝ} (hS : S≠0) :
    (fun x => density a S x-1) = fun x => (a^4/S^2)*normalizedDefect (S⁻¹*x) := by
  funext x
  have e : S⁻¹*x=x/S := by ring
  rw [e]
  by_cases hx : x=0
  · simp [hx,density,normalizedDefect]
  · unfold density normalizedDefect
    field_simp [hS,hx]
    ring

theorem density_derivative_formula (n : ℕ) (a : ℝ) {S : ℝ} (hS : S≠0) (x : ℝ) :
    iteratedDeriv n (fun t => density a S t-1) x =
      a^4/S^2*(S⁻¹^n*iteratedDeriv n normalizedDefect (S⁻¹*x)) := by
  have hn : ContDiff ℝ n normalizedDefect := normalizedDefect_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [density_rescaled a hS,iteratedDeriv_const_mul]
  · rw [iteratedDeriv_comp_const_mul hn]
  · exact (hn.comp (contDiff_const.mul contDiff_id)).contDiffAt

theorem uniform_scaled_derivatives (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a S x : ℝ), 0<S →
      S^n*|iteratedDeriv n (fun t => density a S t-1) x| ≤ a^4/S^2*C := by
  obtain ⟨C,hC,hb⟩ := defect_derivative_bound n
  refine ⟨C,hC,fun a S x hS => ?_⟩
  rw [density_derivative_formula n a hS.ne']
  simp only [abs_mul,abs_of_nonneg (show 0≤a^4/S^2 by positivity),
    abs_of_nonneg (show 0≤S⁻¹^n by positivity)]
  calc
    _ = a^4/S^2 * |iteratedDeriv n normalizedDefect (S⁻¹*x)| := by
      rw [inv_pow]; field_simp [hS.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb _) (by positivity)

/-- The manuscript takes gluing radius R=a^(1/8). Parameterizing by R avoids
fractional powers: a=R^8 and squared gluing radius S=R². -/
theorem eighth_power_scale (n : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ R x : ℝ, 0<R →
    (R^2)^n*|iteratedDeriv n (fun t => density (R^8) (R^2) t-1) x| ≤ C*R^28 := by
  obtain ⟨C,hC,h⟩ := uniform_scaled_derivatives n
  refine ⟨C,hC,fun R x hR => (h (R^8) (R^2) x (sq_pos_of_pos hR)).trans_eq ?_⟩
  field_simp [hR.ne']

end Ricci5.Kummer.Radial
