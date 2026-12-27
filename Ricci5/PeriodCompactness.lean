import Ricci5.PeriodMatrixInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing from rescaled tests to uniform bounds over the whole shrinking family. -/
noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Operator
namespace Ricci5.PeriodMoments

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem pairingMatrix_tendsto {ι : Type*} {l : Filter ι} {q m : ι → Fin 3 → H}
    {u v : Fin 3 → H} (hq : ∀ i, Tendsto (fun p => q p i) l (𝓝 (u i)))
    (hm : ∀ j, Tendsto (fun p => m p j) l (𝓝 (v j))) :
    Tendsto (fun p => pairingMatrix (q p) (m p)) l (𝓝 (pairingMatrix u v)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => (hq i).inner (hm j)

/-- The matrix limit needs only pointwise convergence in fixed material coordinates
and an integrable majorant of each product. The ambient L² spaces need not converge. -/
theorem integrated_matrix_tendsto {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (q m : ℕ → Fin 3 → S → H) (u v : Fin 3 → S → H) (b : Fin 3 → Fin 3 → S → ℝ)
    (hmeas : ∀ n i j, AEStronglyMeasurable (fun x => ⟪q n i x, m n j x⟫_ℝ) μ)
    (hbi : ∀ i j, Integrable (b i j) μ)
    (hb : ∀ n i j, ∀ᵐ x ∂μ, ‖q n i x‖*‖m n j x‖ ≤ b i j x)
    (hq : ∀ i, ∀ᵐ x ∂μ, Tendsto (fun n => q n i x) atTop (𝓝 (u i x)))
    (hm : ∀ j, ∀ᵐ x ∂μ, Tendsto (fun n => m n j x) atTop (𝓝 (v j x))) :
    Tendsto (fun n => Matrix.of (fun i j => ∫ x, ⟪q n i x, m n j x⟫_ℝ ∂μ) : ℕ → PeriodMatrix)
      atTop (𝓝 (Matrix.of (fun i j => ∫ x, ⟪u i x, v j x⟫_ℝ ∂μ))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_integral_of_dominated_convergence (b i j) (fun n => hmeas n i j) (hbi i j)
  · intro n
    filter_upwards [hb n i j] with x hx
    exact (abs_real_inner_le_norm _ _).trans hx
  · filter_upwards [hq i, hm j] with x hx hy
    exact hx.inner hy

/-- If every sequence of degenerating parameters has a subsequence with a nonsingular
matrix limit, one scale threshold and one inverse bound work for all parameters.
The limit may depend on the subsequence. -/
theorem uniform_inverse_of_subsequences {P : Type*} (scale : P → ℝ) (A : P → PeriodMatrix)
    (hcompact : ∀ p : ℕ → P, Tendsto (fun n => scale (p n)) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : PeriodMatrix, G.det ≠ 0 ∧
        Tendsto (fun n => A (p (φ n))) atTop (𝓝 G)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p, |scale p| < δ → (A p).det ≠ 0 ∧ ‖(A p)⁻¹‖ ≤ C := by
  classical
  by_contra no
  have bad (n : ℕ) : ∃ p, |scale p| < 1/((n:ℝ)+1) ∧
      ¬ ((A p).det ≠ 0 ∧ ‖(A p)⁻¹‖ ≤ (n:ℝ)+1) := by
    by_contra none
    apply no
    refine ⟨1/((n:ℝ)+1), (n:ℝ)+1, by positivity, by positivity, ?_⟩
    intro p hp
    by_contra hbad
    exact none ⟨p,hp,hbad⟩
  choose p hs hb using bad
  have hscale : Tendsto (fun n => scale (p n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hs n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,hφ,G,hG,hlim⟩ := hcompact p hscale
  have hg := eventually_inverse_bound hG hlim
  have hinf : Tendsto (fun n => (φ n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨n,hgood,hlarge⟩ := (hg.and (hinf.eventually_ge_atTop (2*‖G⁻¹‖))).exists
  exact hb (φ n) ⟨hgood.1,hgood.2.trans (by linarith)⟩

end Ricci5.PeriodMoments
