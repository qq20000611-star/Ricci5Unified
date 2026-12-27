import Ricci5.KummerCoreArithmetic
import Ricci5.KummerWindowForcingBounds
import Ricci5.KummerSmoothHodgeRows
import Ricci5.KummerUniformCoercivity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Every globally smooth covector has finite forcing on each fixed
background. No bounded-data assumption is needed in the coercive estimate. -/
noncomputable section
open Set Metric
open scoped ENNReal
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder

private def coreSet (P : BackgroundScale) : Set (C2 × E) :=
  (closedBall 0 P.a⁻¹ ×ˢ closedBall 0 1) ∩ {z | P.a^2*radiusSq (CenteredCap.location z.1 z.2)≤P.S}

theorem core_forcing_bounded (P : BackgroundScale) (δ : ℝ) {u : OneForm} (hu : SmoothInCharts u) {α : ℝ}
    (hα : α≤1) (b : Tip) (s : Bool) (k : I) :
    ∃ B : ℝ, 0≤B ∧ ∀ p h, h≤1 → Admissible P h (.core b s p) →
      CubeBound ((LocalPatch.core b s p).rows P δ u k) h α B := by
  have K : IsCompact (coreSet P) := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le (continuous_const.mul (radiusSq_continuous.comp CenteredCap.location_smooth.continuous)) continuous_const)
  have sm (z) (hz : z∈coreSet P) := core_rows_smooth P δ hu b s k (z:=z) (by
    change radiusSq (CapScale.dilate P.a _) < _
    rw [CapScale.dilate_radius]
    have fit := P.fit
    exact hz.2.trans_lt (by linarith [core_sq_pos,core_sq_le]))
  obtain ⟨B,hB,H⟩ := compact_cube_bounds K sm hα
  refine ⟨B,hB,fun p h h1 ok => H p h h1 (fun x hx => ?_)⟩
  have extent := ok.1
  have bound : ‖p‖≤P.a⁻¹ := by rw [←one_div]; exact (le_div_iff₀ P.ha).mpr (by simpa only [mul_comm] using extent)
  exact ⟨⟨mem_closedBall_zero_iff.mpr bound,closedBall_subset_closedBall h1 hx⟩,ok.2.2 x hx⟩

private def shellSet (P : BackgroundScale) (s : Bool) : Set (ShellParameters × E) :=
  ((Icc P.a coreRadius ×ˢ closedBall 0 1) ×ˢ closedBall 0 1) ∩ {z | P.a≤‖lead s (location z.1.2 z.2)‖ ∧
    flatNorm (shellPoint z)≤(3/4)*coreRadius^2}

theorem shell_forcing_bounded (P : BackgroundScale) (δ : ℝ) {u : OneForm} (hu : SmoothInCharts u) {α : ℝ}
    (hα : α≤1) (b : Tip) (s : Bool) (k : I) :
    ∃ B : ℝ, 0≤B ∧ ∀ r z h, h≤1 → Admissible P h (.shell b s r z) →
      CubeBound ((LocalPatch.shell b s r z).rows P δ u k) h α B := by
  have leadC : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
  have K : IsCompact (shellSet P s) := ((isCompact_Icc.prod (isCompact_closedBall _ _)).prod
    (isCompact_closedBall _ _)).inter_right ((isClosed_le continuous_const (leadC.comp
      (location_smooth.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).norm).inter
      (isClosed_le (flatNorm_continuous.comp shell_point_smooth.continuous) continuous_const))
  have sm (z) (hz : z∈shellSet P s) := shell_rows_smooth P δ hu b s k (z:=z) (P.ha.trans_le hz.1.1.1.1) (by
    have e : lead s (shellPoint z)=z.1.1 • lead s (location z.1.2 z.2) := by cases s <;> rfl
    rw [e]
    exact smul_ne_zero (P.ha.trans_le hz.1.1.1.1).ne' (norm_pos_iff.mp (P.ha.trans_le hz.2.1)))
    (hz.2.2.trans_lt (by core_bound))
  obtain ⟨B,hB,H⟩ := compact_cube_bounds K sm hα
  refine ⟨B,hB,fun r z h h1 ok => H (r,z) h h1 (fun x hx => ?_)⟩
  obtain ⟨l,bound,_⟩ := ok.2.2.2 x hx
  refine ⟨⟨⟨⟨ok.1,ok.2.1⟩,unit_closedBall ok.2.2.1⟩,closedBall_subset_closedBall h1 hx⟩,l,?_⟩
  simpa only [shellPoint,flatNorm_scale] using bound

theorem smooth_forcing_finite (P : BackgroundScale) {δ α : ℝ} (hδ : δ≤1) (hα : 0≤α) (hα' : α≤1)
    {u : OneForm} (hu : SmoothInCharts u) : Memℓp (forcingSample (P:=P) δ α (physicalForcing P δ u)) ∞ := by
  let J := Tip × Bool × I
  choose C hc cap using (fun j : J => core_forcing_bounded P δ hu hα' j.1 j.2.1 j.2.2)
  choose S hs shell using (fun j : J => shell_forcing_bounded P δ hu hα' j.1 j.2.1 j.2.2)
  choose W hw win using (fun k : I => window_forcing_bounded P hu hα' k)
  obtain ⟨T,upper⟩ := finite_upper (fun j : J => max (C j) (max (S j) (W j.2.2)))
  let B := max 0 T
  have hB : 0≤B := le_max_left _ _
  apply finite_forcing_iff.mpr
  refine ⟨B,hB,?_⟩
  intro c h hh h1 ok k
  have raw : CubeBound (physicalForcing P δ u c k) h α B := by
    cases c with
    | core b s p => exact (cap (b,s,k) p h h1 ok).mono ((le_max_left _ _).trans ((upper (b,s,k)).trans (le_max_right _ _)))
    | shell b s r z => exact (shell (b,s,k) r z h h1 ok).mono ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((upper (b,s,k)).trans (le_max_right _ _))))
    | window t => exact (win k t h h1 ok).mono ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((upper (0,false,k)).trans (le_max_right _ _))))
  have wpos := rowWeight_pos δ hh c
  have wle : rowWeight δ h c≤1 := by
    cases c <;> first | exact le_rfl | exact Real.rpow_le_one hh.le h1 (sub_nonneg.mpr hδ)
  have dpos := mul_pos wpos (Real.rpow_pos_of_pos hh α)
  have scale : rowWeight δ h c*h^α≤1 := mul_le_one₀ wle (Real.rpow_nonneg hh.le _) (Real.rpow_le_one hh.le h1 hα)
  have v := (le_div_iff₀ wpos).mpr (mul_le_of_le_one_right hB wle)
  have d := (le_div_iff₀ dpos).mpr (mul_le_of_le_one_right hB scale)
  exact ⟨fun x hx => (raw.1 x hx).trans v,(raw.mono d).2⟩

/-- The physical forcing size is finite for every smooth covector and
every fixed admissible background. -/
def smoothForcingNorm (P : BackgroundScale) {δ α : ℝ} (hδ : δ≤1) (hα : 0≤α) (hα' : α≤1)
    {u : OneForm} (hu : SmoothInCharts u) : ℝ := ‖forcingData (smooth_forcing_finite P hδ hα hα' hu)‖

theorem uniform_smooth_hodge_estimate {δ α : ℝ} (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ (P : BackgroundScale), SmallScale P ε → ∀ {u : OneForm} (hu : SmoothInCharts u),
      ∀ y : Resolved, Real.sqrt (mass P δ u y)≤C*smoothForcingNorm P (hδ'.le.trans zero_le_one) hα.le hα'.le hu := by
  obtain ⟨ε,C,hε,hC,H⟩ := uniform_weighted_forcing_norm hδ hδ' hα hα'
  exact ⟨ε,C,hε,hC,fun P small _ hu => H P small _ hu (smooth_forcing_finite P (hδ'.le.trans zero_le_one) hα.le hα'.le hu)⟩

end Ricci5.Kummer.Concentration
