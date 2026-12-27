import Ricci5.KummerFrechetSmul

/-! A small common factor in the jets of a vector field is preserved
when a smoothly varying operator is applied to that field. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry

theorem small_apply_bound {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → X →L[ℝ] Y} {g : E → X} {x : E} {M N : ℕ → ℝ} {a : ℝ}
    (_ha : 0 ≤ a) (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x)
    (bf : ∀ k, ‖iteratedFDeriv ℝ k f x‖ ≤ M k)
    (bg : ∀ k, ‖iteratedFDeriv ℝ k g x‖ ≤ N k * a) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z => f z (g z)) x‖ ≤ frechetSmulCost M N n * a := by
  obtain ⟨U,hu,hx,sm⟩ := (hf.prodMk hg).contDiffOn' (m:=n) (by simp) (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ x),Set.univ_inter] at sm
  have h := norm_iteratedFDerivWithin_clm_apply (n:=n) (f:=f) (g:=g)
    sm.fst sm.snd hu.uniqueDiffOn hx le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hu hx] at h
  rw [frechetSmulCost,scalarProductCost,Finset.sum_mul]
  refine h.trans (Finset.sum_le_sum ?_)
  intro i _
  rw [mul_assoc _ (N (n-i)) a]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (bf i) (Nat.cast_nonneg _))
    (bg (n-i)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (bf i)))

end Ricci5.Kummer.RealGeometry
