import Ricci5.KummerSeedCapEvolution

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Simultaneous localization of the Fourier boundary and of an ambient
metric given only on the open preterminal strip. No extension of that metric
past the collapse time is assumed. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Bundle Manifold
open scoped ContDiff Manifold
namespace Ricci5.Kummer.MovingDisk
open RealGeometry CircleHeat DifferentialGeometry Ricci5.Parabolic DifferentialGeometry.Geometry.Curvature

abbrev AxialGram := (R4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (R4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ
def SmoothStripMetric {h : ℝ} (b : Tip) (g : timeStrip h → SmoothRiemannianMetric axialModel (AxialPatch b)) :=
  ContMDiff ((𝓘(ℝ,ℝ)).prod axialModel) (axialModel.prod 𝓘(ℝ,AxialGram)) ∞
    (fun p : timeStrip h × AxialPatch b => TotalSpace.mk' AxialGram
      (E:=fun x : AxialPatch b => TangentSpace axialModel x →L[ℝ] TangentSpace axialModel x →L[ℝ] ℝ)
      p.2 ((g p.1).inner p.2))

theorem localized_seed_and_time (m : ℕ) :
    ∃ h : ℝ, 0<h ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0, ∀ t₀ : timeStrip h,
      ∃ (τ : ℝ → timeStrip h) (B : ℝ × Circle → Cut) (sm : SmoothTimeCut B) (D : RealTimeInterval),
        (0:ℝ)∈D.regular ∧ (∀ t∈D.carrier, (τ t).val=t₀.val+t) ∧
        (∀ t∈D.carrier, ∀ z, (B (t,z)).val=circleCut m lam (t₀.val+t,z)) ∧
        ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ τ := by
  obtain ⟨h,hh,small⟩ := seed_material_cut m
  refine ⟨h,hh,?_⟩
  filter_upwards [small] with lam hl
  obtain ⟨F,hF,sF⟩ := hl
  intro t₀
  obtain ⟨u,su,inside,germ⟩ := Ricci5.Analysis.smooth_local_time (show t₀.val∈Ioo (-h) 0 from t₀.property)
  let τ (t : ℝ) : timeStrip h := ⟨u t,inside t⟩
  have st : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ τ := fun x =>
    (ContMDiffAt.subtypeVal_comp_iff (timeStrip h) τ x).mp (su.contMDiff x)
  let B (p : ℝ × Circle) := F (τ p.1,p.2)
  have sm : SmoothTimeCut B := sF.comp ((st.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨ε,pos,agree⟩ := Metric.eventually_nhds_iff.mp germ
  let atZero : (0:ℝ)∈Ioo (-ε) ε := ⟨neg_lt_zero.mpr pos,pos⟩
  let D := RealTimeInterval.openInterval (-ε) ε 0 atZero
  have physical (t : ℝ) (ht : t∈D.carrier) : (τ t).val=t₀.val+t := by
    have mem : t∈Ioo (-ε) ε := ht
    exact agree (by simpa [Real.dist_eq,abs_lt] using mem)
  refine ⟨τ,B,sm,D,atZero,physical,fun t ht z => (hF (τ t,z)).trans
    (congrArg (fun d => circleCut m lam (d,z)) (physical t ht)),st⟩

theorem seed_metric_family_evolution {ι : Type} [Fintype ι] (m : ℕ) (b : Tip) :
    ∃ h : ℝ, 0<h ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0, ∀ t₀ : timeStrip h,
      ∃ (τ : ℝ → timeStrip h) (B : ℝ × Circle → Cut) (sm : SmoothTimeCut B) (D : RealTimeInterval),
        (0:ℝ)∈D.regular ∧ (∀ t∈D.carrier, (τ t).val=t₀.val+t) ∧
        (∀ t∈D.carrier, ∀ z, (B (t,z)).val=circleCut m lam (t₀.val+t,z)) ∧
        ∀ g : timeStrip h → SmoothRiemannianMetric axialModel (AxialPatch b), SmoothStripMetric b g →
          let q := materialMetric b (sm.slice 0) sm (g ∘ τ)
          ∀ lower : ι → ι → DriftPotentialData (q 0) D, DirichletEvolutionOn D q lower := by
  obtain ⟨h,hh,small⟩ := localized_seed_and_time m
  refine ⟨h,hh,?_⟩
  filter_upwards [small] with lam hl
  intro t₀
  obtain ⟨τ,B,sm,D,atZero,physical,cap,st⟩ := hl t₀
  refine ⟨τ,B,sm,D,atZero,physical,cap,?_⟩
  intro g hg q lower
  let G := materialConnection b (sm.slice 0) sm (g ∘ τ) D
  have jointly := hg.comp ((st.comp (contMDiff_fst (J:=axialModel) (N:=AxialPatch b))).prodMk contMDiff_snd)
  have smoothG : MetricFamilySmoothOn D G.metric :=
    materialMetric_family b (sm.slice 0) sm D (g ∘ τ) jointly.contMDiffOn
  exact coupled_evolving_cometric (G:=G) smoothG atZero lower

end Ricci5.Kummer.MovingDisk
