import Ricci5.KummerFamilyUniform
import Ricci5.KummerHolderWeight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform convergence in weighted size for one fixed background.
The dual metric and the weight are evaluated at the moving point. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.RealGeometry.Localize.Smoothing
open CanonicalForm CapMetric FibreWeight HodgeAffine
open Concentration Concentration.Physical Concentration.Physical.CutMetric

variable {u : OneForm} {β : ℝ} (D : Smoothing u β)

theorem chart_uniform (ha : 0 < β) (hb : β < 1) (i : ChartIndex) :
    TendstoLocallyUniformlyOn (fun n => representative (D.form n) i)
      (representative u i) atTop i.domain := by
  apply family_locally_uniform (D.holder_chart ha.le hb.le i) ha
  intro z hz
  let p : i.domain := ⟨z,hz⟩
  let F := i.atParam p
  simp only [representative,dite_eq_left hz]
  exact (D.tendsto_form (i.param p) (F.components.symm (1,0))).prodMk_nhds
    (D.tendsto_form (i.param p) (F.components.symm (0,1)))

private theorem mass_error_tendsto (P : BackgroundScale) (δ : ℝ)
    (ha : 0 < β) (hb : β < 1) (y : Resolved) :
    Tendsto (fun z : ℕ × Resolved => mass P δ (D.form z.1 - u) z.2)
      (atTop ×ˢ 𝓝 y) (𝓝 0) := by
  obtain ⟨⟨i,p,e⟩,hf⟩ := P.has_adapted_frame y
  subst y
  rw [← i.param_embedding.map_nhds_eq p,prod_map_right,tendsto_map'_iff]
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 p
  have pt : Tendsto (fun z : ℕ × i.domain => z.2.val) l (𝓝 p.val) :=
    (continuous_subtype_val.tendsto p).comp tendsto_snd
  have rep : Tendsto (fun z : ℕ × i.domain => representative (D.form z.1 - u) i z.2.val)
      l (𝓝 0) := by
    have lim := i.domain_open.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp
      (D.chart_uniform ha hb i) p.val p.property
    rw [Metric.uniformity_eq_comap_nhds_zero,tendsto_comap_iff] at lim
    apply tendsto_iff_dist_tendsto_zero.mpr
    have lift : Tendsto (fun z : ℕ × i.domain => (z.1,z.2.val)) l (atTop ×ˢ 𝓝 p.val) :=
      tendsto_fst.prodMk pt
    refine (lim.comp lift).congr ?_
    intro z
    simp only [comp_apply,representative_sub,dist_zero_right,← dist_eq_norm]
    exact dist_comm _ _
  have num := ((chart_dual_continuous P i).tendsto _).comp (pt.prodMk_nhds rep)
  have zero : chartDual P i p.val 0 = 0 := by
    have a := dual_in_frame P (i.atParam p) hf 0
    rw [(dual_zero_iff _ _ _).mpr rfl] at a
    exact a.symm
  have wt : Continuous (fun z => (fourth P.a z) ^ (δ/2)) :=
    (fourth_continuous P.a).rpow_const (fun z => Or.inl (fourth_pos P.ha z).ne')
  have den := ((wt.comp i.param_embedding.continuous).tendsto p).comp
    (show Tendsto (Prod.snd : ℕ × i.domain → i.domain) l (𝓝 p) from tendsto_snd)
  have h := num.div den (Real.rpow_pos_of_pos (fourth_pos P.ha _) _).ne'
  simp only [zero,zero_div] at h
  apply h.congr'
  filter_upwards [tendsto_snd.eventually
    (((i.active_open P.S).preimage i.param_embedding.continuous).mem_nhds hf)] with z hz
  change chartDual P i z.2.val (representative (D.form z.1 - u) i z.2.val) /
      (fourth P.a (i.param z.2)) ^ (δ/2) = mass P δ (D.form z.1 - u) (i.param z.2)
  rw [mass,representative_at,dual_in_frame P (i.atParam z.2) hz]
  rfl

theorem weight_uniform (P : BackgroundScale) (ν : ℝ) (ha : 0 < β) (hb : β < 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, atWeight (geometry P) (ν+2) (D.form n - u) ε := by
  let Q := fun U : Set Resolved => ∀ᶠ n in atTop,
    ∀ y ∈ U, mass P (-(ν+2)) (D.form n - u) y ≤ ε^2
  suffices h : Q univ by
    filter_upwards [h] with n hn
    exact (weight_iff _ _ _ he.le).mpr (fun y => hn y (mem_univ _))
  refine isCompact_univ.induction_on (p:=Q) (by simp [Q]) ?_ ?_ ?_
  · intro U V sub b
    filter_upwards [b] with n hn y hy
    exact hn y (sub hy)
  · intro U V b c
    filter_upwards [b,c] with n hn kn y hy
    exact hy.elim (hn y) (kn y)
  intro y _
  rw [nhdsWithin_univ]
  have e : ∀ᶠ z : ℕ × Resolved in atTop ×ˢ 𝓝 y,
      mass P (-(ν+2)) (D.form z.1 - u) z.2 ≤ ε^2 :=
    ((D.mass_error_tendsto P (-(ν+2)) ha hb y).eventually_lt_const (sq_pos_of_pos he)).mono
      (fun _ h => h.le)
  exact mem_prod_iff_right.mp e

end Ricci5.Kummer.RealGeometry.Localize.Smoothing
