import Ricci5.KummerOnBallTools

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Compactness upgrades sequential interior bounds to a common radius and
a common bound. The admissibility test can depend on the trial scale, with
no monotonicity requirement. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder

theorem uniform_interior {ι : Type*} (ok : ℝ → ι → Prop) (field : ι → E → E)
    {K : Set E} {α : ℝ} (hK : IsCompact K)
    (h : ∀ (a : ℕ → ι) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) →
      (∀ n, 0 < e n) → (∀ n, ok (e n) (a n)) →
      ∀ p ∈ K, InteriorAt p α (fun n => field (a n))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, ok δ a → ∀ p ∈ K, OnBall (field a) p δ α δ⁻¹ := by
  by_contra! bad
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have pos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have lim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a ha x hx violates using fun n => bad (e n) (pos n)
  obtain ⟨p,hp,φ,hφ,conv⟩ := hK.tendsto_subseq hx
  have lim' := lim.comp hφ.tendsto_atTop
  have bound := h (a ∘ φ) (e ∘ φ) lim' (fun n => pos (φ n)) (fun n => ha (φ n)) p hp
  obtain ⟨n,hn⟩ := (bound.moving conv lim' (fun n => pos (φ n))).exists
  exact violates (φ n) hn

end Ricci5.Kummer.Schauder.SecondOrder
