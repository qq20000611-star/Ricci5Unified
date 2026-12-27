import Ricci5.KummerHolderCompact

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Pointwise convergence of a family with uniform local Hölder control
is locally uniform. On a compact set this gives one convergence threshold
for all parameter values and all chart locations. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Concentration
open RealGeometry.Localize

variable {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F]

/-- The local estimate passes to the limit on pairs of points. Together
with convergence at the center, this controls the entire neighbourhood. -/
theorem family_locally_uniform {K : Set X} {f : ℕ → X → F} {v : X → F} {α : ℝ}
    (hf : ∀ z ∈ K, UniformHolderNear α f z) (ha : 0 < α)
    (lim : ∀ z ∈ K, Tendsto (fun n => f n z) atTop (𝓝 (v z))) :
    TendstoLocallyUniformlyOn f v atTop K := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε he x hx
  obtain ⟨U,hU,_,C,_,_,d⟩ := hf x hx
  have cont : Continuous (fun y => C * dist x y ^ α) :=
    continuous_const.mul ((Real.continuous_rpow_const ha.le).comp (continuous_const.dist continuous_id))
  have near : {y | C * dist x y ^ α < ε/3} ∈ 𝓝 x :=
    cont.continuousAt.eventually (gt_mem_nhds (by
      simp only [dist_self,Real.zero_rpow ha.ne',mul_zero]
      exact div_pos he (by norm_num)))
  refine ⟨K ∩ (U ∩ {y | C * dist x y ^ α < ε/3}),
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (inter_mem hU near)),?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (lim x hx) (ε/3) (by positivity)] with n hn
  rintro y ⟨hy,hu,ys⟩
  have estimate (i : ℕ) := d i x (mem_of_mem_nhds hU) y hu
  have pass := le_of_tendsto ((lim x hx).dist (lim y hy)) (.of_forall estimate)
  change C * dist x y ^ α < ε/3 at ys
  rw [dist_comm] at hn pass
  calc
    dist (v y) (f n y) ≤ dist (v y) (v x) + dist (v x) (f n y) := dist_triangle _ _ _
    _ ≤ dist (v y) (v x) + (dist (v x) (f n x) + dist (f n x) (f n y)) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by linarith only [pass,hn,estimate n,ys]

theorem compact_family_uniform {K : Set X} (hK : IsCompact K)
    {f : ℕ → X → F} {v : X → F} {α : ℝ}
    (hf : ∀ z ∈ K, UniformHolderNear α f z) (ha : 0 < α)
    (lim : ∀ z ∈ K, Tendsto (fun n => f n z) atTop (𝓝 (v z))) :
    TendstoUniformlyOn f v atTop K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (family_locally_uniform hf ha lim)

end Ricci5.Kummer.Concentration
