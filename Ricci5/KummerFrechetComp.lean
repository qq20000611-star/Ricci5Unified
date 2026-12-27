import Ricci5.KummerCompositeBounds

/-! Fréchet derivative bounds for a composition at a single point.
The open neighborhoods are chosen for each finite order separately,
so the hypotheses require only pointwise smoothness. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.RealGeometry

def frechetCompCost (M N : ℕ → ℝ) (n : ℕ) : ℝ := compositeCost N M n

theorem frechetCompCost_pos (M N : ℕ → ℝ) (n : ℕ) : 0 < frechetCompCost M N n :=
  compositeCost_pos N M n

theorem frechet_comp_bound {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} {M N : ℕ → ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g (f x))
    (bf : ∀ n, ‖iteratedFDeriv ℝ n f x‖ ≤ M n)
    (bg : ∀ n, ‖iteratedFDeriv ℝ n g (f x)‖ ≤ N n) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ frechetCompCost M N n := by
  have df : ContDiffAt ℝ n f x := hf.of_le (by simp)
  have dg : ContDiffAt ℝ n g (f x) := hg.of_le (by simp)
  obtain ⟨V,v,opV,hV⟩ := mem_nhds_iff.mp (dg.eventually (by simp))
  obtain ⟨U,u,opU,hU⟩ := mem_nhds_iff.mp ((df.eventually (by simp)).and
    (hf.continuousAt.eventually (opV.mem_nhds hV)))
  have sf : ContDiffOn ℝ n f U := fun _ hy => (u hy).1.contDiffWithinAt
  have sg : ContDiffOn ℝ n g V := fun y hy =>
    (show ContDiffAt ℝ n g y from v hy).contDiffWithinAt
  have map : MapsTo f U V := fun _ hy => (u hy).2
  let K (A : ℕ → ℝ) := 1 + ∑ i ∈ Finset.range (n+1), |A i|
  have major (A : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) : A i ≤ K A := by
    refine (le_abs_self _).trans ?_
    exact (Finset.single_le_sum (f:=fun j => |A j|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_add_of_nonneg_left zero_le_one)
  have outer (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i g V (f x)‖ ≤ K N := by
    rw [iteratedFDerivWithin_of_isOpen i opV hV]
    exact (bg i).trans (major N hi)
  have inner (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f U x‖ ≤ (K M)^i := by
    rw [iteratedFDerivWithin_of_isOpen i opU hU]
    have one : 1 ≤ K M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact ((bf i).trans (major M hi)).trans (le_self_pow₀ one (Nat.ne_of_gt lo))
  rw [← iteratedFDerivWithin_of_isOpen n opU hU]
  exact norm_iteratedFDerivWithin_comp_le sg sf le_rfl opV.uniqueDiffOn
    opU.uniqueDiffOn map hU outer inner

end Ricci5.Kummer.RealGeometry
