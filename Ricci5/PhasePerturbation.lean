import Ricci5.PeriodicCapScale
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Stability of the reference cap under errors in all three period
components, with the weight used for the input ball of the gluing problem. -/

noncomputable section
open Set
namespace Ricci5.CircleHeat

abbrev PeriodVector := EuclideanSpace ℝ (Fin 3)

def seedVector (m : ℕ) (lam s z : ℝ) : PeriodVector :=
  (lam^2) • !₂[jet 0 (2*m) 0 0 s z, jet 0 (2*m+1) 0 0 s z, (0:ℝ)]

theorem seedVector_norm (m : ℕ) (lam s z : ℝ) :
    ‖seedVector m lam s z‖ = lam^2 * seedNorm (2*m) s z := by
  rw [seedVector, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      EuclideanSpace.norm_eq]
  simp [seedNorm, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]

theorem sqrt_seedVector_norm (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (s z : ℝ) :
    Real.sqrt ‖seedVector m lam s z‖ = seedRadius m lam s z := by
  rw [seedVector_norm, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]
  rfl

private theorem radius_stability (u e : PeriodVector) (he : ‖e‖ ≤ ‖u‖/2) :
    Real.sqrt ‖u‖/2 ≤ Real.sqrt ‖u+e‖ ∧ Real.sqrt ‖u+e‖ ≤ 2*Real.sqrt ‖u‖ := by
  have h := Real.sq_sqrt (norm_nonneg u)
  have lo : ‖u‖ ≤ ‖u+e‖+‖e‖ := by simpa using norm_sub_le (u+e) e
  have hi := norm_add_le u e
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [norm_nonneg u]
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [norm_nonneg u]⟩

/-- A single positive tolerance works near both events for all amplitudes.
The actual corrected three-vector is nonzero and its cap radius stays
between one half and twice the reference radius. -/
theorem corrected_radius_comparable (m : ℕ) :
    ∃ b R : ℝ, 0 < b ∧ 0 < R ∧ ∀ lam s x r : ℝ,
      0 < lam → s ≤ 0 → 0 < r → r ≤ R → r^2 = x^2-s →
        ∀ a ∈ ({Real.pi/2, -(Real.pi/2)} : Set ℝ), ∀ e : PeriodVector,
          ‖e‖ ≤ b*lam^2*r^(2*m+1) →
          let u := seedVector m lam s (a+x)
          u+e ≠ 0 ∧ seedRadius m lam s (a+x)/2 ≤ Real.sqrt ‖u+e‖ ∧
            Real.sqrt ‖u+e‖ ≤ 2*seedRadius m lam s (a+x) := by
  obtain ⟨c,_,R,hc,hR,_,h⟩ := periodic_seed_bounds (2*m)
  refine ⟨c/4,R,by positivity,hR,?_⟩
  intro lam s x r hlam hs hr hrR hrad a ha e he
  dsimp only
  have lo := (h s x r hs hr hrR hrad a ha).1
  have hn := (seedNorm_comparison (2*m) s (a+x)).1
  have hbase : 0 < seedNorm (2*m) s (a+x) := by
    have pos := mul_pos hc (pow_pos hr (2*m+1))
    linarith
  have hhalf : ‖e‖ ≤ ‖seedVector m lam s (a+x)‖/2 := by
    rw [seedVector_norm]
    apply he.trans
    calc
      c/4*lam^2*r^(2*m+1) = lam^2*(c*r^(2*m+1)/2)/2 := by ring
      _ ≤ _ := by gcongr; linarith only [lo,hn]
  have hst := radius_stability _ _ hhalf
  rw [sqrt_seedVector_norm m hlam.le] at hst
  refine ⟨?_,hst⟩
  intro hz
  rw [hz, norm_zero, Real.sqrt_zero] at hst
  have hp : 0 < seedRadius m lam s (a+x) := mul_pos hlam (Real.sqrt_pos.mpr hbase)
  linarith only [hp, hst.1]

end Ricci5.CircleHeat
