import Ricci5.KummerCoreArithmetic
import Ricci5.KummerFamilyUniform
import Ricci5.KummerHolderMoving
import Ricci5.KummerApproximationTests

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! For one fixed background, the centres and evaluation points of
all admissible core and shell tests lie in compact parameter sets.
Local Hölder estimates there give uniform convergence of each row. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness
open RealGeometry.Localize
namespace Physical

private theorem moving_uniform_on {X : Type*} [PseudoMetricSpace X]
    (P : BackgroundScale) (ν : ℝ) {u : OneForm} {β : ℝ} (D : Smoothing u β)
    (ha : 0 < β) (j : I) (c : X → LocalPatch) (π : X → E)
    {K : Set X} (hK : IsCompact K)
    (hf : ∀ z ∈ K, UniformHolderNear β
      (fun n y => sourceValues P ν (D.form n) (c y) j (π y)) z)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ K, |sourceValues P ν (D.form n) (c y) j (π y) -
      sourceValues P ν u (c y) j (π y)| ≤ ε := by
  have h := compact_family_uniform (v:=fun y => sourceValues P ν u (c y) j (π y))
    hK hf ha (fun y _ => sourceValues_tendsto P ν D.tendsto_form (c y) j (π y))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε he] with n hn y hy
  rw [← Real.dist_eq,dist_comm]
  exact (hn y hy).le

theorem core_family_uniform (P : BackgroundScale) (ν : ℝ) {u : OneForm} {β : ℝ}
    (D : Smoothing u β) (ha : 0 < β) (hb : β < 1) (b : Tip) (s : Bool) (j : I)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p h, h ≤ 1 → Admissible P h (.core b s p) →
      ∀ x ∈ closedBall (0:E) h, |sourceValues P ν (D.form n) (.core b s p) j x -
        sourceValues P ν u (.core b s p) j x| ≤ ε := by
  let K : Set (C2 × E) := (closedBall 0 P.a⁻¹ ×ˢ closedBall 0 1) ∩
    {z | P.a^2 * radiusSq (CenteredCap.location z.1 z.2) ≤ P.S}
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le (continuous_const.mul (radiusSq_continuous.comp
      CenteredCap.location_smooth.continuous)) continuous_const)
  have hf (z) (hz : z ∈ K) := core_values_holder P (-(ν+2)) D ha.le hb.le b s j (z:=z) (by
    change radiusSq (CapScale.dilate P.a _) < _
    rw [CapScale.dilate_radius]
    have fit := P.fit
    exact hz.2.trans_lt (by linarith [core_sq_pos,core_sq_le]))
  have lim := moving_uniform_on P ν D ha j
    (fun z : C2 × E => .core b s z.1) Prod.snd hK hf he
  filter_upwards [lim] with n hn p h h1 ok x hx
  have bound : ‖p‖ ≤ P.a⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ P.ha).mpr (by simpa only [mul_comm] using! ok.1)
  refine hn (p,x) ⟨⟨mem_closedBall_zero_iff.mpr bound,closedBall_subset_closedBall h1 hx⟩,?_⟩
  change P.a^2 * radiusSq (CenteredCap.location p x) ≤ P.S
  simp only [Admissible] at ok
  grind only

theorem shell_family_uniform (P : BackgroundScale) (ν : ℝ) {u : OneForm} {β : ℝ}
    (D : Smoothing u β) (ha : 0 < β) (hb : β < 1) (b : Tip) (s : Bool) (j : I)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r z h, h ≤ 1 → Admissible P h (.shell b s r z) →
      ∀ x ∈ closedBall (0:E) h, |sourceValues P ν (D.form n) (.shell b s r z) j x -
        sourceValues P ν u (.shell b s r z) j x| ≤ ε := by
  let K : Set (ShellParameters × E) :=
    ((Icc P.a coreRadius ×ˢ closedBall 0 1) ×ˢ closedBall 0 1) ∩
      {z | P.a ≤ ‖lead s (location z.1.2 z.2)‖ ∧ flatNorm (shellPoint z) ≤ (3/4)*coreRadius^2}
  have leadC : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
  have hK : IsCompact K := ((isCompact_Icc.prod (isCompact_closedBall _ _)).prod
    (isCompact_closedBall _ _)).inter_right ((isClosed_le continuous_const (leadC.comp
      (location_smooth.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).norm).inter
      (isClosed_le (flatNorm_continuous.comp shell_point_smooth.continuous) continuous_const))
  have hf (z) (hz : z ∈ K) := shell_values_holder P (-(ν+2)) D ha.le hb.le b s j (z:=z)
    (P.ha.trans_le hz.1.1.1.1) (by
      have e : lead s (shellPoint z) = z.1.1 • lead s (location z.1.2 z.2) := by cases s <;> rfl
      rw [e]
      exact smul_ne_zero (P.ha.trans_le hz.1.1.1.1).ne' (norm_pos_iff.mp (P.ha.trans_le hz.2.1)))
    (hz.2.2.trans_lt (by core_bound))
  have lim := moving_uniform_on P ν D ha j
    (fun z : ShellParameters × E => .shell b s z.1.1 z.1.2) Prod.snd hK hf he
  filter_upwards [lim] with n hn r z h h1 ok x hx
  have row := ok.2.2.2 x hx
  have bound : r^2 * flatNorm (location z x) ≤ (3/4)*coreRadius^2 := by
    grind only
  refine hn ((r,z),x) ⟨⟨⟨⟨ok.1,ok.2.1⟩,unit_closedBall ok.2.2.1⟩,
    closedBall_subset_closedBall h1 hx⟩,row.1,?_⟩
  simpa only [shellPoint,flatNorm_scale] using! bound

end Physical
end Ricci5.Kummer.Concentration
