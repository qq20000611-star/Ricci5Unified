import Ricci5.KummerCapFullSlab

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The changing Fourier cap has a scalar material Dirichlet solution over
each specified closed subinterval of the preterminal strip. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Bundle Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace Ricci5.Kummer.MovingDisk
open RealGeometry CircleHeat DifferentialGeometry Ricci5.Parabolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.Dirichlet DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

private local instance {b : Tip} {A : Circle → Cut} {hA : SmoothCut A} :
    MeasurableSpace (AxialTruncation b A hA) := borel _
private local instance {b : Tip} {A : Circle → Cut} {hA : SmoothCut A} :
    BorelSpace (AxialTruncation b A hA) := ⟨rfl⟩

def ScalarSlabEvolution (b : Tip) {A : Circle → Cut} (hA : SmoothCut A) {B : ℝ × Circle → Cut}
    (sm : SmoothTimeCut B) (g : ℝ → SmoothRiemannianMetric axialModel (AxialPatch b))
    (D : RealTimeInterval) {T : ℝ} (ht : 0<T) (sub : Icc (0:ℝ) T⊆D.regular) : Prop :=
    let G := materialConnection b hA sm g D
    let q := G.metric 0
    ∃ hg : MetricFamilySmoothOn D G.metric,
      ∃ (Bv C : ℝ), 0≤C ∧ ∃ hX : ∀ t∈Ico (0:ℝ) T, ∀ x, (G.metric t).inner x 0 0≤0,
        ∃ htr : ∀ t∈Ico (0:ℝ) T, ∀ x, |traceTimeDerivMetric (I:=𝓡∂ 5) G.metric t x|≤Bv,
        ∀ f₀ : Lp ℝ 2 (riemannianVolumeMeasure (I:=𝓡∂ 5) (M:=AxialTruncation b A hA) q),
        ∃ u : timeL2 (H1ComplDirichlet q) T,
          IsIntegratedWeakSolution (G:=G) hg ht.le sub (fun _ => 0) (fun _ => 0) 0 Bv hX htr f₀ u ∧
          ‖u‖^2≤C*‖f₀‖^2

theorem seed_scalar_full_slab (m : ℕ) (b : Tip) :
    ∃ h : ℝ, 0<h ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0, ∀ (t₀ : timeStrip h) (T : ℝ) (ht : 0<T), t₀.val+T<0 →
      ∃ (τ : ℝ → timeStrip h) (B : ℝ × Circle → Cut) (sm : SmoothTimeCut B) (D : RealTimeInterval),
        ∃ sub : Icc (0:ℝ) T⊆D.regular, (∀ t∈D.carrier, (τ t).val=t₀.val+t) ∧
        (∀ t∈D.carrier, ∀ z, (B (t,z)).val=circleCut m lam (t₀.val+t,z)) ∧
        ∀ (A : Circle → Cut) (hA : SmoothCut A)
          (g : timeStrip h → SmoothRiemannianMetric axialModel (AxialPatch b)), SmoothStripMetric b g →
          ScalarSlabEvolution b hA sm (g ∘ τ) D ht sub := by
  obtain ⟨h,hh,good⟩ := seed_prescribed_slab m
  refine ⟨h,hh,?_⟩
  filter_upwards [good] with lam caseLam
  intro t₀ T ht prior
  obtain ⟨τ,B,sm,D,sub,times,radius,st⟩ := caseLam t₀ T ht prior
  refine ⟨τ,B,sm,D,sub,times,radius,?_⟩
  intro A hA g hg
  have jointly := hg.comp ((st.comp (contMDiff_fst (J:=axialModel) (N:=AxialPatch b))).prodMk contMDiff_snd)
  have regular := materialMetric_family b hA sm D (g ∘ τ) jointly.contMDiffOn
  exact ⟨regular,material_scalar_full_slab b hA sm (g ∘ τ) D ht sub regular⟩

end Ricci5.Kummer.MovingDisk
