import Ricci5.KummerBackgroundFredholm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Physical chart domains on shrinking closed balls in the three limiting
geometries. On the cone, the same affine side works on the entire ball.
In the exterior, all sixteen cutoff inequalities hold simultaneously. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
namespace Physical
open FlatHodge hiding OneForm
namespace CutMetric

def capDomain (P : BackgroundScale) : Set R :=
  {x | CapHodgeScale.linear P.a (coord.symm x) ∈ affineDomain ∧
       P.a^2 * radiusSq (coord.symm x) < P.S}

def coneDomain (i : Bool) (r : ℝ) : Set R :=
  {x | lead i (coord.symm x) ≠ 0 ∧ Hopf.mass (r • x) < coreRadius^2}

def flatDomain (P : BackgroundScale) : Set R :=
  {x | quotientPoint (wrap x) ∈ regular ∧
       ∀ b, 2*P.S < denominator b (quotientPoint (wrap x))}

variable {P : ℕ → BackgroundScale} {p : R} {x : ℕ → R} {e r : ℕ → ℝ}

/-- A failing inclusion would give a sequence of failing points
converging to the same limit as the moving centres. -/
private theorem domain_ball {U : ℕ → Set R}
    (hx : Tendsto x atTop (𝓝 p)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ y : ℕ → R,
      Tendsto y atTop (𝓝 p) → ∀ᶠ n in atTop, y n ∈ U (φ n)) :
    ∀ᶠ n in atTop, closedBall (x n) (e n) ⊆ U n := by
  simp only [eventually_atTop,Set.subset_def]
  by_contra! bad
  choose φ hφ y hy fail using bad
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hdist := (tendsto_iff_dist_tendsto_zero.mp hx).comp ht
  have hm : Tendsto (fun n => e (φ n) + dist (x (φ n)) p) atTop (𝓝 0) := by
    simpa only [comp_def,zero_add] using! (he.comp ht).add hdist
  have lim : Tendsto y atTop (𝓝 p) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (x (φ n)) _).trans
      (add_le_add_left (mem_closedBall.mp (hy n)) _)) hm)
  obtain ⟨n,hn⟩ := (h φ ht y lim).exists
  exact fail n hn

theorem cap_domain (shr : Shrinking (geometry ∘ P))
    (hx : Tendsto x atTop (𝓝 p)) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ n in atTop, closedBall (x n) (e n) ⊆ capDomain (P n) := by
  apply domain_ball hx he
  intro φ hφ y hy
  have rad := (radiusSq_continuous.comp coord.symm.continuous).continuousAt.tendsto.comp hy
  have small : Tendsto (fun n => (P (φ n)).a^2/(P (φ n)).S * radiusSq (coord.symm (y n)))
      atTop (𝓝 0) := by
    simpa only [comp_def,zero_mul] using! (shr.ratio.comp hφ).mul rad
  filter_upwards [small_radius (shr.cap.comp hφ) hy,small.eventually_lt_const one_pos] with n hd hs
  rw [div_mul_eq_mul_div,div_lt_one (P (φ n)).hS] at hs
  exact ⟨hd,hs⟩

theorem cone_domain (i : Bool) (hr : Tendsto r atTop (𝓝 0))
    (hp : lead i (coord.symm p) ≠ 0)
    (hx : Tendsto x atTop (𝓝 p)) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ n in atTop, closedBall (x n) (e n) ⊆ coneDomain i (r n) := by
  apply domain_ball hx he
  intro φ hφ y hy
  have lc : Continuous (lead i) := by cases i; exact continuous_fst; exact continuous_snd
  have op := (isOpen_ne_fun (lc.comp coord.symm.continuous) continuous_const).mem_nhds hp
  filter_upwards [hy.eventually op,shell_radius (hr.comp hφ) hy] with n hn hm
  exact ⟨hn,hm⟩

theorem flat_domain (shr : Shrinking (geometry ∘ P)) (hp : p ∈ Exterior.domain)
    (hx : Tendsto x atTop (𝓝 p)) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ n in atTop, closedBall (x n) (e n) ⊆ flatDomain (P n) := by
  apply domain_ball hx he
  intro φ hφ y hy
  have reg : quotientPoint (wrap p) ∈ regular := regular_of_not_half hp
  have qc : Continuous quotientPoint := continuous_quotient_mk'
  have lim := (qc.comp continuous_wrap).continuousAt.tendsto.comp hy
  have sizes : Tendsto (fun n => 2*(P (φ n)).S) atTop (𝓝 0) := by
    simpa only [comp_def,mul_zero] using! (shr.cut.comp hφ).const_mul 2
  have small (b : Tip) : ∀ᶠ n in atTop,
      2*(P (φ n)).S < denominator b (quotientPoint (wrap (y n))) := by
    have nn : 0 ≤ denominator b (quotientPoint (wrap p)) := denomAt_nonneg _
    exact sizes.eventually_lt ((continuous_denominator b).continuousAt.tendsto.comp lim)
      (lt_of_le_of_ne nn (Ne.symm ((regular_iff _).mp reg b)))
  filter_upwards [hy.eventually (Exterior.domain_open.mem_nhds hp),eventually_all.mpr small]
    with n hn hs
  exact ⟨regular_of_not_half hn,hs⟩

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
