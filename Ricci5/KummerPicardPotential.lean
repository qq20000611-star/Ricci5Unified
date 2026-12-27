import Ricci5.KummerNormalizedPotentialLimit
import Ricci5.KummerPotentialSchauderCharts
import Ricci5.KummerNonlinearPicardBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The global untruncated Picard potential, with a single additive
constant fixed on the compact K3. Every marked physical chart gives
ordinary C² convergence with identified first and second derivatives. -/
noncomputable section
open Set Metric Function Filter Topology MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms

def picardIncrement (u : ℕ → Resolved → ℝ) (n : ℕ) (x : Resolved) := u (n+1) x-u n x

theorem increment_linear (P : BackgroundScale) {u : ℕ → Resolved → ℝ}
    (sm : ∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (u n)) (n : ℕ) :
    mongeLinear P (picardIncrement u n)=(fun x => mongeLinear P (u (n+1)) x-mongeLinear P (u n) x) := by
  funext x
  unfold picardIncrement
  simpa only [one_mul,neg_one_mul,picardIncrement,sub_eq_add_neg] using mongeLinear_combine P (sm (n+1)) (sm n) 1 (-1) x

theorem picard_holder_cover {α : ℝ} (hα : 0<α) (hu : 368*α≤1) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ [MeasurableSpace Resolved] (μ : Measure Resolved) [IsFiniteMeasure μ]
        [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] (u : ℕ → Resolved → ℝ),
        (∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (u n)) → u 0=(fun _ => 0) →
        (∀ n x, mongeLinear P (u (n+1)) x=scalarSeed P μ x-mongeDensity P (u n) 0 x) →
        ∀ y, ∃ (c : LocalPatch) (h : ℝ) (ok : Admissible P h c) (ne : Nonempty (patchIndex c).domain)
          (C : PotentialSeriesChart (picardIncrement u) y), C.chart=@realizedChart _ P c h ok ne ∧ C.radius=h/2 ∧
          ∀ n x, x∈ball (0:E) C.radius → ∀ z∈ball (0:E) C.radius,
            let f := picardIncrement u n ∘ C.chart
            ‖fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ f) z‖≤C.majorant n*‖x-z‖^α := by
  obtain ⟨r,M,hr,hM,it⟩ := kummer_untruncated_picard hα hu
  obtain ⟨s,hs,charts⟩ := potential_schauder_holder_charts hα (by linarith only [hα,hu])
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro R hR P ha hS _ μ _ _ _ u sm initial eqn y
  obtain ⟨rr,rs⟩ := lt_min_iff.mp hR.2
  obtain ⟨c,h,ok,ne,z,K,hp,_,hz,pos,k0,est⟩ := charts R ⟨hR.1,rs⟩ P ha hS y
  letI : Nonempty (patchIndex c).domain := ne
  let e := realizedChart ok
  let S := M*R^26
  have sp : 0<S := mul_pos hM (pow_pos hR.1 _)
  let B (n : ℕ) := S*(1/2:ℝ)^n
  have bp (n) : 0≤B n := mul_nonneg sp.le (pow_nonneg (by norm_num) _)
  have smooth (n) : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (picardIncrement u n) := (sm (n+1)).sub (sm n)
  have forcing (n) : ScalarForcingBound P (-(1/4):ℝ) α (mongeLinear P (picardIncrement u n)) (B n) := by
    rw [increment_linear P sm]
    exact (it R ⟨hR.1,rr⟩ P ha hS μ u sm initial eqn n).2
  have d (n) := est (smooth n) (bp n) (forcing n)
  refine ⟨c,h,ok,ne,⟨e,h/2,z,closedBall_subset_ball (by linarith : h/4<h/2) hz,pos,?_,fun n => K*B n,?_,?_,
    fun n x hx => (d n x hx).1,fun n x hx => (d n x hx).2.1⟩,rfl,rfl,fun n x hx z hz => (d n x hx).2.2 z hz⟩
  · rw [show e.source=ball (0:E) h from realized_source ok]
    exact ball_subset_ball (by linarith)
  · exact ((summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_left S).mul_left K
  · intro n x hx
    exact pulled_potential_smooth ok (ball_subset_closedBall (ball_subset_ball (by linarith : h/2≤h) hx)) (smooth n)

theorem picard_potential_cover {α : ℝ} (hα : 0<α) (hu : 368*α≤1) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ [MeasurableSpace Resolved] (μ : Measure Resolved) [IsFiniteMeasure μ]
        [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] (u : ℕ → Resolved → ℝ),
        (∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (u n)) → u 0=(fun _ => 0) →
        (∀ n x, mongeLinear P (u (n+1)) x=scalarSeed P μ x-mongeDensity P (u n) 0 x) →
        ∀ y, ∃ (c : LocalPatch) (h : ℝ) (ok : Admissible P h c) (ne : Nonempty (patchIndex c).domain)
          (C : PotentialSeriesChart (picardIncrement u) y), C.chart=@realizedChart _ P c h ok ne ∧ C.radius=h/2 := by
  obtain ⟨r,hr,cover⟩ := picard_holder_cover hα hu
  refine ⟨r,hr,?_⟩
  intro R hR P ha hs _ μ _ _ _ u sm ini eqn y
  obtain ⟨c,h,ok,ne,D,hc,rad,_⟩ := cover R hR P ha hs μ u sm ini eqn y
  exact ⟨c,h,ok,ne,D,hc,rad⟩

theorem picard_global_potential {α : ℝ} (hα : 0<α) (hu : 368*α≤1) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ [MeasurableSpace Resolved] (μ : Measure Resolved) [IsFiniteMeasure μ]
        [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] (u : ℕ → Resolved → ℝ),
        (∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (u n)) → u 0=(fun _ => 0) →
        (∀ n x, mongeLinear P (u (n+1)) x=scalarSeed P μ x-mongeDensity P (u n) 0 x) →
        ∀ base : Resolved, ∃ v : Resolved → ℝ, v base=0 ∧ ∀ y, ∃ (c : LocalPatch) (h : ℝ)
          (ok : Admissible P h c) (ne : Nonempty (patchIndex c).domain) (z : E),
          let e := @realizedChart _ P c h ok ne
          z∈ball (0:E) (h/2) ∧ e z=y ∧ ContDiffOn ℝ 2 (v ∘ e) (ball (0:E) (h/2)) ∧
          ∀ x∈ball (0:E) (h/2), fderiv ℝ (v ∘ e) x=∑' n, fderiv ℝ (picardIncrement u n ∘ e) x ∧
            fderiv ℝ (fderiv ℝ (v ∘ e)) x=∑' n, fderiv ℝ (fderiv ℝ (picardIncrement u n ∘ e)) x := by
  obtain ⟨r,hr,charts⟩ := picard_potential_cover hα hu
  refine ⟨r,hr,?_⟩
  intro R hR P ha hs _ μ _ _ _ u sm initial eqn base
  have cover := charts R hR P ha hs μ u sm initial eqn
  have existsChart (p : Resolved) : Nonempty (PotentialSeriesChart (picardIncrement u) p) := by
    obtain ⟨_,_,_,_,C,_,_⟩ := cover p
    exact ⟨C⟩
  refine ⟨normalizedPotential (picardIncrement u) base,normalizedPotential_base _ _,?_⟩
  intro y
  obtain ⟨c,h,ok,ne,C,chart,radius⟩ := cover y
  refine ⟨c,h,ok,ne,C.center,?_,?_,?_⟩
  · simpa only [←radius] using C.inner
  · simpa only [←chart] using C.represents
  · simpa only [←chart,←radius] using normalizedPotential_chart existsChart base C

end Ricci5.Kummer.Variational
