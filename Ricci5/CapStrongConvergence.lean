import Ricci5.CapAncientCore

/-! Dominated convergence in the fibre Hilbert space, using arbitrary
pointwise representatives. The null sets can vary with the parameter. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.CapHeat
variable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

theorem norm_sq_of_rep {v : Lp E 2 μ} {f : X → E} (e : f=ᵐ[μ] v) :
    ‖v‖^2=∫ x, ‖f x‖^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e] with x h
  rw [h,real_inner_self_eq_norm_sq]

theorem strong_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → X → E} {g : X → E} {F : ι → Lp E 2 μ} {G : Lp E 2 μ} {B : X → ℝ}
    (b : MemLp B 2 μ) (rep : ∀ᶠ i in l, f i=ᵐ[μ] F i) (lim : g=ᵐ[μ] G)
    (bound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ ≤ B x)
    (pt : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto F l (𝓝 G) := by
  have mg := (Lp.memLp G).ae_eq lim.symm
  have maj := b.add mg.norm
  have ib := (memLp_two_iff_integrable_sq_norm maj.aestronglyMeasurable).mp maj
  let q := fun i x => ‖f i x-g x‖^2
  have sq : ∀ᶠ i in l, (∫ x, q i x ∂μ)=‖F i-G‖^2 := by
    filter_upwards [rep] with i e
    exact (norm_sq_of_rep ((e.sub lim).trans (Lp.coeFn_sub (F i) G).symm)).symm
  have hs : Tendsto (fun i => ∫ x, q i x ∂μ) l (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ ib
    · filter_upwards [pt] with x h
      simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using
        ((h.sub_const (g x)).norm.pow 2)
    · filter_upwards [rep] with i e
      have m := (Lp.memLp (F i)).ae_eq e.symm
      exact (m.aestronglyMeasurable.sub mg.aestronglyMeasurable).norm.pow 2
    · filter_upwards [bound] with i hi
      filter_upwards [hi] with x h
      unfold q
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sub_le _ _).trans ((add_le_add h (le_refl ‖g x‖)).trans (le_abs_self _))
  rw [integral_zero] at hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have p := (Real.continuous_sqrt.tendsto _).comp (hs.congr' sq)
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using p

end Ricci5.Kummer.CapHeat
