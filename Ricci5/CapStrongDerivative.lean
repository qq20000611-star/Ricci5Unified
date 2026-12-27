import Ricci5.CapStrongConvergence

/-! Differentiating metric L² representatives on a convex interval.
In particular this applies to a one-sided time derivative at the end
of a past slab. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.CapHeat
variable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

theorem strong_derivWithin {f d : ℝ → X → E} {F : ℝ → Lp E 2 μ} {D : Lp E 2 μ}
    {s : Set ℝ} {t : ℝ} {B : X → ℝ} (hs : Convex ℝ s) (ht : t∈s)
    (b : MemLp B 2 μ) (rep : ∀ r∈s, f r=ᵐ[μ] F r) (target : d t=ᵐ[μ] D)
    (diff : ∀ r∈s, ∀ x, HasDerivWithinAt (fun u => f u x) (d r x) s r)
    (bound : ∀ r∈s, ∀ x, ‖d r x‖≤B x) : HasDerivWithinAt F D s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine strong_dominated (f:=fun r x => slope (fun u => f u x) t r) b ?_ target ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [rep r hr.1,rep t ht,Lp.coeFn_sub (F r) (F t),
      Lp.coeFn_smul ((r-t)⁻¹) (F r-F t)] with x v w m n
    rw [slope_def_module,slope_def_module,n,Pi.smul_apply,m,Pi.sub_apply,v,w]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    apply ae_of_all
    intro x
    have z : r-t≠0 := sub_ne_zero.mpr (show r≠t from hr.2)
    have m := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun r => f r x) (f':=fun r => d r x) (fun r u => diff r u x)
      (fun r u => bound r u x) ht hr.1
    rw [slope_def_module,norm_smul,norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr z)).mpr (m.trans_eq (mul_comm _ _))
  · exact ae_of_all _ fun x => hasDerivWithinAt_iff_tendsto_slope.mp (diff t ht x)

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {T t : ℝ} {f d : ℝ → H}

def extendPast (T : ℝ) (f d : ℝ → H) (t : ℝ) : H :=
  if t≤T then f t else f T+(t-T) • d T

theorem extendPast_eq (ht : t≤T) (f d : ℝ → H) : extendPast T f d t=f t :=
  if_pos ht

theorem extendPast_deriv (h : ∀ r≤T, HasDerivWithinAt f (d r) (Iic T) r)
    (ht : t≤T) : HasDerivAt (extendPast T f d) (d t) t := by
  have l : HasDerivWithinAt (extendPast T f d) (d t) (Iic T) t :=
    (h t ht).congr_of_mem (fun _ m => extendPast_eq m f d) ht
  rcases ht.eq_or_lt with rfl|e
  · have r : HasDerivWithinAt (extendPast t f d) (d t) (Ici t) t := by
      have a : HasDerivAt (fun r => f t+(r-t) • d t) (d t) t := by
        simpa using ((((hasDerivAt_id' t).sub_const t).smul_const (d t)).const_add (f t))
      refine a.hasDerivWithinAt.congr_of_mem ?_ (show t∈Ici t from mem_Ici.mpr le_rfl)
      intro r hr
      rcases (show t≤r from hr).eq_or_lt with rfl|p
      · simp [extendPast]
      · exact if_neg (not_le.mpr p)
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using l.union r
  · exact l.hasDerivAt (Iic_mem_nhds e)
end

end Ricci5.Kummer.CapHeat
