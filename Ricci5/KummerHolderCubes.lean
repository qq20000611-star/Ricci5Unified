import Ricci5.KummerCoreArithmetic
import Ricci5.KummerHolderMoving
import Ricci5.KummerHolderWindow
import Ricci5.KummerShellTestRadius

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Fixed-background estimates for the moving chart tests. The bound is
shared by every term of a locally bounded Hölder family, radius and center. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness
open RealGeometry.Localize
namespace Physical

private def coreFamilySet (P : BackgroundScale) : Set (C2 × E) :=
  (closedBall 0 P.a⁻¹ ×ˢ closedBall 0 1) ∩ {z | P.a^2*radiusSq (CenteredCap.location z.1 z.2)≤P.S}

theorem core_sequence_bounded (P : BackgroundScale) (δ : ℝ) {α : ℝ}
    (D : HolderFamily α) (ha : 0 < α) (hb : α ≤ 1) (b : Tip) (s : Bool) (k : I) :
    ∃ B : ℝ, 0≤B ∧ ∀ n p h, h≤1 → Admissible P h (.core b s p) →
      CubeBound ((LocalPatch.core b s p).values P δ (D.form n) k) h α B := by
  have K : IsCompact (coreFamilySet P) := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le (continuous_const.mul (radiusSq_continuous.comp CenteredCap.location_smooth.continuous)) continuous_const)
  have sm (z) (hz : z∈coreFamilySet P) := family_core_values_holder P δ D ha.le hb b s k (z:=z) (by
    change radiusSq (CapScale.dilate P.a _) < _
    rw [CapScale.dilate_radius]
    have fit := P.fit
    exact hz.2.trans_lt (by linarith [core_sq_pos,core_sq_le]))
  obtain ⟨B,hB,H⟩ := compact_family_cube_bounds K sm ha
  refine ⟨B,hB,fun n p h h1 ok => H n p h (fun x hx => ?_)⟩
  have extent := ok.1
  have bound : ‖p‖≤P.a⁻¹ := by rw [←one_div]; exact (le_div_iff₀ P.ha).mpr (by simpa only [mul_comm] using! extent)
  exact ⟨⟨mem_closedBall_zero_iff.mpr bound,closedBall_subset_closedBall h1 hx⟩,ok.2.2 x hx⟩

private def shellFamilySet (P : BackgroundScale) (s : Bool) : Set (ShellParameters × E) :=
  ((Icc P.a coreRadius ×ˢ closedBall 0 1) ×ˢ closedBall 0 1) ∩ {z | P.a≤‖lead s (location z.1.2 z.2)‖ ∧
    flatNorm (shellPoint z)≤(3/4)*coreRadius^2}

theorem shell_sequence_bounded (P : BackgroundScale) (δ : ℝ) {α : ℝ}
    (D : HolderFamily α) (ha : 0 < α) (hb : α ≤ 1) (b : Tip) (s : Bool) (k : I) :
    ∃ B : ℝ, 0≤B ∧ ∀ n r z h, h≤1 → Admissible P h (.shell b s r z) →
      CubeBound ((LocalPatch.shell b s r z).values P δ (D.form n) k) h α B := by
  have leadC : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
  have K : IsCompact (shellFamilySet P s) := ((isCompact_Icc.prod (isCompact_closedBall _ _)).prod
    (isCompact_closedBall _ _)).inter_right ((isClosed_le continuous_const (leadC.comp
      (location_smooth.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).norm).inter
      (isClosed_le (flatNorm_continuous.comp shell_point_smooth.continuous) continuous_const))
  have sm (z) (hz : z∈shellFamilySet P s) := family_shell_values_holder P δ D ha.le hb b s k (z:=z) (P.ha.trans_le hz.1.1.1.1) (by
    have e : lead s (shellPoint z)=z.1.1 • lead s (location z.1.2 z.2) := by cases s <;> rfl
    rw [e]
    exact smul_ne_zero (P.ha.trans_le hz.1.1.1.1).ne' (norm_pos_iff.mp (P.ha.trans_le hz.2.1)))
    (hz.2.2.trans_lt (by core_bound))
  obtain ⟨B,hB,H⟩ := compact_family_cube_bounds K sm ha
  refine ⟨B,hB,fun n r z h h1 ok => H n (r,z) h (fun x hx => ?_)⟩
  obtain ⟨l,bound,_⟩ := ok.2.2.2 x hx
  refine ⟨⟨⟨⟨ok.1,ok.2.1⟩,unit_closedBall ok.2.2.1⟩,closedBall_subset_closedBall h1 hx⟩,l,?_⟩
  simpa only [shellPoint,flatNorm_scale] using! bound



theorem family_holder_charts_bounded (P : BackgroundScale) (ν : ℝ) {α : ℝ}
    (D : HolderFamily α) (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ n, SourceCharts P ν α (D.form n) F := by
  let δ := -(ν+2)
  let τ := -(ν+1)
  have hδ : τ ≤ 1 := by dsimp [τ]; linarith
  let J := Tip × Bool × I
  choose C hc cap using (fun j : J => core_sequence_bounded P δ D ha hb.le j.1 j.2.1 j.2.2)
  choose S hs shell using (fun j : J => shell_sequence_bounded P δ D ha hb.le j.1 j.2.1 j.2.2)
  choose W hw win using (fun k : I => D.window_values_bounded P ha hb.le k)
  obtain ⟨T,upper⟩ := finite_upper (fun j : J => max (C j) (max (S j) (W j.2.2)))
  let B := max 0 T
  have hB : 0≤B := le_max_left _ _
  refine ⟨B,hB,?_⟩
  intro n c h hh h1 ok k
  have raw : CubeBound (c.values P δ (D.form n) k) h α B := by
    cases c with
    | core b s p => exact (cap (b,s,k) n p h h1 ok).mono ((le_max_left _ _).trans ((upper (b,s,k)).trans (le_max_right _ _)))
    | shell b s r z => exact (shell (b,s,k) n r z h h1 ok).mono ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((upper (b,s,k)).trans (le_max_right _ _))))
    | window t => exact (win k n t h h1 ok).mono ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((upper (0,false,k)).trans (le_max_right _ _))))
  have wpos := rowWeight_pos τ hh c
  have wle : rowWeight τ h c≤1 := by
    cases c <;> first | exact le_rfl | exact Real.rpow_le_one hh.le h1 (sub_nonneg.mpr hδ)
  have dpos := mul_pos wpos (Real.rpow_pos_of_pos hh α)
  have scale : rowWeight τ h c*h^α≤1 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg hh.le _) wle).trans (Real.rpow_le_one hh.le h1 ha.le)
  have v := (le_div_iff₀ wpos).mpr (mul_le_of_le_one_right hB wle)
  have d := (le_div_iff₀ dpos).mpr (mul_le_of_le_one_right hB scale)
  exact ⟨fun x hx => (raw.1 x hx).trans v,(raw.mono d).2⟩

theorem core_family_bounded (P : BackgroundScale) (δ : ℝ) {u : OneForm} {α : ℝ}
    (D : Smoothing u α) (ha : 0 < α) (hb : α ≤ 1) (b : Tip) (s : Bool) (k : I) :
    ∃ B : ℝ, 0≤B ∧ ∀ n p h, h≤1 → Admissible P h (.core b s p) →
      CubeBound ((LocalPatch.core b s p).values P δ (D.form n) k) h α B :=
  core_sequence_bounded P δ D.family ha hb b s k

theorem shell_family_bounded (P : BackgroundScale) (δ : ℝ) {u : OneForm} {α : ℝ}
    (D : Smoothing u α) (ha : 0 < α) (hb : α ≤ 1) (b : Tip) (s : Bool) (k : I) :
    ∃ B : ℝ, 0≤B ∧ ∀ n r z h, h≤1 → Admissible P h (.shell b s r z) →
      CubeBound ((LocalPatch.shell b s r z).values P δ (D.form n) k) h α B :=
  shell_sequence_bounded P δ D.family ha hb b s k

theorem holder_charts_bounded (P : BackgroundScale) (ν : ℝ) {α : ℝ} {u : OneForm}
    (D : Smoothing u α) (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ n, SourceCharts P ν α (D.form n) F :=
  family_holder_charts_bounded P ν D.family lo ha hb

end Physical
end Ricci5.Kummer.Concentration
