import Ricci5.KummerSeedScalarForcing

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform smallness of the first continuous scalar correction on the scale
path a=R⁸ and S=R², including its weighted local second derivatives. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight

theorem seed_schauder_rate {δ α : ℝ} (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1) :
    ∃ r d C : ℝ, 0<r ∧ 0<d ∧ 0<C ∧ ∀ R∈Ioo (0:ℝ) r,
      ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 → ∀ y : Resolved, ∃ (c : LocalPatch) (h : ℝ),
        d≤h ∧ h≤1 ∧ Admissible P h c ∧ (∃ x∈closedBall (0:E) (h/4), AtCoordinate P y x c) ∧
        ∀ [MeasurableSpace Resolved] (μ : Measure Resolved) [IsFiniteMeasure μ]
          [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] {f : Resolved → ℝ},
          ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f → (∀ z, Forms.mongeLinear P f z=scalarSeed P μ z) →
          let u := scalarGradient P (fun z => (f z:ℂ))
          (∀ z : Resolved, Real.sqrt (mass P δ u z)≤C*R^26) ∧ GradientBound P δ α u c h (C*R^26) := by
  obtain ⟨ε,d,C₀,C₁,hε,hd,h₀,h₁,sc⟩ := uniform_scalar_schauder hδ hδ' hα hα'
  obtain ⟨H,hH,force⟩ := scalarSeed_forcing (hδ'.le.trans zero_le_one) hα.le hα'.le
  let M := cutoffDerivativeBound
  let K := 1+4*M+H
  have hM : 0≤M := cutoffDerivativeBound_spec.1
  have hK : 0<K := by dsimp only [K]; positivity
  have small (n : ℕ) (hn : n≠0) : ∀ᶠ R : ℝ in 𝓝 0, R^n<ε :=
    (continuous_id.pow n).continuousAt.eventually_lt continuousAt_const (by simpa [hn] using hε)
  have cont : Continuous (fun R : ℝ => M/2*R^28) := by fun_prop
  have data : ∀ᶠ R : ℝ in 𝓝 0, M/2*R^28<1/2 :=
    cont.continuousAt.eventually_lt continuousAt_const (by norm_num)
  have full := (small 8 (by decide)).and ((small 2 (by decide)).and ((small 14 (by decide)).and
    (data.and (gt_mem_nhds (by norm_num : (0:ℝ)<1)))))
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp full
  refine ⟨r,d,(C₀+C₁)*K,hr,hd,mul_pos (add_pos h₀ h₁) hK,?_⟩
  intro R hR P ha hS y
  have good := inc (show R∈ball (0:ℝ) r by simpa [Real.dist_eq,abs_of_pos hR.1] using hR.2)
  have ne := hR.1.ne'
  have one : R≤1 := good.2.2.2.2.le
  have ratio : P.a^2/P.S=R^14 := by rw [ha,hS]; field_simp [ne]
  have young : SmallScale P ε := by
    unfold SmallScale; rw [ratio,ha,hS]; exact ⟨good.1,good.2.1,good.2.2.1⟩
  have se : seedError P=M/2*R^28 := by
    unfold seedError M; rw [ha,hS]; field_simp [ne]
  have mulR : P.a^4/P.S^3=R^26 := by rw [ha,hS]; field_simp [ne]
  have leB : 8*seedError P+H*(P.a^4/P.S^3)≤K*R^26 := by
    rw [se,mulR]
    have pow2 := pow_le_one₀ hR.1.le one (n:=2)
    have drop := mul_le_of_le_one_right (by positivity : 0≤R^26) pow2
    have pow28 : R^28≤R^26 := by calc
      _ = R^26*R^2 := by ring
      _ ≤ _ := drop
    dsimp only [K]
    nlinarith [mul_le_mul_of_nonneg_left pow28 hM,show 0≤R^26 by positivity]
  obtain ⟨c,h,size,upper,ok,atv,est⟩ := sc P young y
  refine ⟨c,h,size,upper,ok,atv,?_⟩
  intro _ μ _ _ _ f hf eqn
  have seed := force P μ (ha ▸ pow_le_one₀ hR.1.le one) (se ▸ good.2.2.2.1.le)
  rw [←funext eqn] at seed
  have hB : 0≤8*seedError P+H*(P.a^4/P.S^3) := by
    rw [se,mulR]; positivity
  obtain ⟨sup,der⟩ := est hf hB seed
  have large (u : ℝ) (hu : 0≤u) (cp : u≤C₀+C₁) :
      u*(8*seedError P+H*(P.a^4/P.S^3))≤(C₀+C₁)*K*R^26 := by
    rw [mul_assoc]
    exact mul_le_mul cp leB hB (add_pos h₀ h₁).le
  exact ⟨fun z => (sup z).trans (large C₀ h₀.le (le_add_of_nonneg_right h₁.le)),
    der.mono le_rfl (large C₁ h₁.le (le_add_of_nonneg_left h₀.le))⟩

end Ricci5.Kummer.Variational
