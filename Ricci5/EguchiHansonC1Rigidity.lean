import Ricci5.EguchiHansonCapEnergyLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Negative-weight rigidity for actual C¹ covectors on both EH charts.
The local approximations are used only inside the maximum argument. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.HodgeOverlap
open CanonicalForm CapMetric Wirtinger EHMaximum ChartCompactness CapSmoothing

private theorem affine_energy_cont {a : ℝ} (ha : 0<a) :
    Continuous (fun z : C2 × C2 => affineDualSquare a z.1 z.2) := by
  have hQ : Continuous (Q a) := Real.continuous_sqrt.comp (continuous_const.add fibreSquare_smooth.continuous)
  have hh : Continuous CapMetric.weight := weight_smooth.continuous
  have hc : Continuous coefficient := (contDiff_const.mul contDiff_snd |>.mul
    (Complex.conjCLE.contDiff.comp contDiff_fst) : ContDiff ℝ (⊤ : ℕ∞) coefficient).continuous
  have hn (s : ℂ) : (CapMetric.weight s : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (weight_pos s).ne'
  unfold affineDualSquare dualSquare toCoframe
  fun_prop (disch := intro z; first | exact hn _ | exact (Q_pos ha _).ne')

private theorem smooth_energy_limit {a : ℝ} (ha : 0<a) {w : C2 → C2} (hw : ContDiff ℝ 1 w)
    {r : ℕ → ℝ} (hn : ∀ n,r n≠0) (hr : Tendsto r atTop (𝓝 0))
    {x : ℕ → C2} {q : C2} (hx : Tendsto x atTop (𝓝 q)) :
    Tendsto (fun n => affineDualSquare a (x n)
      (ChartCompactness.coordinates (smoothForm w hw (r n) (hn n)) (x n))) atTop
      (𝓝 (affineDualSquare a q (w q))) := by
  have H (j : Fin 2) := smoothForm_value_tendsto hw hn hr hx j
  let z n := ChartCompactness.coordinates (smoothForm w hw (r n) (hn n)) (x n)
  have hp : Tendsto z atTop (𝓝 (w q)) := (H 0).prodMk_nhds (H 1)
  have pair : Tendsto (fun n => (x n,z n)) atTop (𝓝 (q,w q)) := hx.prodMk_nhds hp
  have L := ((affine_energy_cont ha).tendsto (q,w q)).comp pair
  exact L

private theorem smooth_energy_lower {a : ℝ} (ha : 0<a) {w : C2 → C2} (hw : ContDiff ℝ 1 w)
    (hz : ∀ p, residual a ha w p=0) {r : ℕ → ℝ} (hn : ∀ n,r n≠0) (hr : Tendsto r atTop (𝓝 0))
    {x : ℕ → C2} {q : C2} (hx : Tendsto x atTop (𝓝 q)) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n in atTop, -ε ≤ lap a (fun y => affineDualSquare a y
      (ChartCompactness.coordinates (smoothForm w hw (r n) (hn n)) y)) (x n) := by
  let V n := smoothForm w hw (r n) (hn n)
  have err := source_tendsto ha hw hz hn hr hx
  have realErr : Tendsto (fun n => 16*((source (inverse a ha) (V n)).val (x n)).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.zero_re,mul_zero] using
      (tendsto_const_nhds (x:=(16:ℝ))).mul (Complex.continuous_re.continuousAt.tendsto.comp err)
  filter_upwards [realErr.eventually_const_lt (neg_lt_zero.mpr hε)] with n bound
  exact bound.le.trans (energy_source_lower ha (V n) (x n))

set_option maxHeartbeats 1000000 in
/-- The two homogeneous affine Hodge rows force a C¹ cap field of negative
weight to vanish, for every positive EH parameter. -/
theorem c1_weighted_zero {a δ : ℝ} (ha : 0<a) (hδ : δ<0) {w : Bool → C2 → C2}
    (hs : ∀ i, ContDiff ℝ 1 (w i)) (hw : Agree w) (hr : ∀ i p, residual a ha (w i) p=0)
    (hg : ∃ C R : ℝ, ∀ i p, R≤fibreSquare p →
      affineDualSquare a p (w i p)≤C*(1+fibreSquare p)^(δ/2)) : ∀ i p, w i p=0 := by
  let E (i : Bool) (p : C2) := affineDualSquare a p (w i p)
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have radii : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (n : ℕ) : r n≠0 := by dsimp [r]; positivity
  let V (n : ℕ) (i : Bool) := smoothForm (w i) (hs i) (r n) (hn n)
  let U (n : ℕ) (i : Bool) (p : C2) := affineDualSquare a p (ChartCompactness.coordinates (V n i) p)
  have hE (i : Bool) : Continuous (E i) := (affine_energy_cont ha).comp
    (continuous_id.prodMk (hs i).continuous)
  have hu (n : ℕ) (i : Bool) : ContDiff ℝ 2 (U n i) := by
    have sm : ContDiff ℝ (⊤ : ℕ∞) (ChartCompactness.coordinates (V n i)) :=
      (smooth (V n i 0)).prodMk (smooth (V n i 1))
    exact dualSquare_smooth ha ((coframe_smooth sm).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤)))
  have agree : Compatible E := dualSquare_agrees ha (coframe_agree hw)
  obtain ⟨C,R,H⟩ := hg
  have decay : Tendsto (fun t : ℝ => C*(1+t)^(δ/2)) atTop (𝓝 0) := by
    have ht₀ : Tendsto (fun t : ℝ => 1+t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    have ht₁ := (tendsto_rpow_neg_atTop (show 0< -(δ/2) by linarith)).comp ht₀
    simpa [Function.comp_def] using (tendsto_const_nhds (x:=C) (f:=atTop)).mul ht₁
  have away (ε : ℝ) (hε : 0<ε) : ∃ M : ℝ, ∀ i p, M≤fibreSquare p → E i p≤ε := by
    obtain ⟨M,hM⟩ := eventually_atTop.mp (decay.eventually_lt_const hε)
    exact ⟨max R M,fun i p hp => (H i p ((le_max_left _ _).trans hp)).trans
      (hM _ ((le_max_right _ _).trans hp)).le⟩
  have bounds : ∀ i p, E i p≤0 := by
    exact nonpos_of_chart_approximations (f:=E) (u:=U) ha hE agree hu
      (fun i φ hφ x q hx => smooth_energy_limit ha (hs i) (fun n => hn (φ n))
        (radii.comp hφ.tendsto_atTop) hx)
      (fun i φ hφ x q hx => smooth_energy_lower ha (hs i) (hr i) (fun n => hn (φ n))
        (radii.comp hφ.tendsto_atTop) hx) away
  intro i p
  have co : toCoframe p (w i p)=0 := (dualSquare_eq_zero ha (p:=p) (u:=toCoframe p (w i p))).mp
    (le_antisymm (bounds i p) (dualSquare_nonneg ha p (toCoframe p (w i p))))
  have ev (v : C2) : HodgeAffine.covPair (w i p) v=0 := by
    rw [← coframe_eval,co]
    simp [covalue]
  exact Prod.ext (by simpa [HodgeAffine.covPair] using ev (1,0)) (by simpa [HodgeAffine.covPair] using ev (0,1))

end Ricci5.Kummer.HodgeOverlap
