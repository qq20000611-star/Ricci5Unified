import Ricci5.KummerScalarProductBounds

/-! A pointwise Leibniz estimate in arbitrary normed real spaces.
At a given finite order we may shrink to a common open neighbourhood
for the two factors. The cost is the same scalar sum in every dimension. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry

def frechetSmulCost (M N : ℕ → ℝ) (n : ℕ) : ℝ := scalarProductCost M N n

theorem frechetSmulCost_nonneg {M N : ℕ → ℝ}
    (hm : ∀ k, 0 ≤ M k) (hn : ∀ k, 0 ≤ N k) (n : ℕ) :
    0 ≤ frechetSmulCost M N n :=
  scalarProductCost_nonneg hm hn n

theorem frechet_smul_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} {g : E → F} {x : E} {M N : ℕ → ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x)
    (bf : ∀ k, ‖iteratedFDeriv ℝ k f x‖ ≤ M k)
    (bg : ∀ k, ‖iteratedFDeriv ℝ k g x‖ ≤ N k) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z => f z • g z) x‖ ≤ frechetSmulCost M N n := by
  obtain ⟨U,hu,hx,sm⟩ := (hf.prodMk hg).contDiffOn' (m:=n) (by simp) (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ x), Set.univ_inter] at sm
  have h := norm_iteratedFDerivWithin_smul_le (n:=n) (f:=f) (g:=g)
    sm.fst sm.snd hu.uniqueDiffOn hx le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hu hx] at h
  refine h.trans (Finset.sum_le_sum ?_)
  intro i _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (bf i) (Nat.cast_nonneg _))
    (bg (n-i)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (bf i)))

end Ricci5.Kummer.RealGeometry
