import Ricci5.KummerSeedMetricFamily
import Ricci5.KummerNonlocalEnergy
import Ricci5.KummerCircleMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Weak evolution with fibrewise nonlocal couplings on a fixed cap of
any smooth reference radius, when the physical cap has the Fourier radius. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Bundle Manifold
open scoped ContDiff Manifold
namespace Ricci5.Kummer.MovingDisk
open RealGeometry CircleHeat DifferentialGeometry Ricci5.Parabolic DifferentialGeometry.Geometry.Curvature

theorem seed_nonlocal_evolution {ι : Type} [Fintype ι] (m : ℕ) (b : Tip) :
    ∃ h : ℝ, 0<h ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0, ∀ t₀ : timeStrip h,
      ∃ (τ : ℝ → timeStrip h) (B : ℝ × Circle → Cut) (sm : SmoothTimeCut B) (D : RealTimeInterval),
        (0:ℝ)∈D.regular ∧ (∀ t∈D.carrier, (τ t).val=t₀.val+t) ∧
        (∀ t∈D.carrier, ∀ z, (B (t,z)).val=circleCut m lam (t₀.val+t,z)) ∧
        ∀ (A : Circle → Cut) (hA : SmoothCut A)
          (g : timeStrip h → SmoothRiemannianMetric axialModel (AxialPatch b)), SmoothStripMetric b g →
          let q := materialMetric b hA sm (g ∘ τ)
          ∀ lower : ι → ι → EnergyLower (q 0) D,
            DirichletOperatorEvolution D q (fun i j => (lower i j).operator) := by
  obtain ⟨h,hh,small⟩ := localized_seed_and_time m
  refine ⟨h,hh,?_⟩
  filter_upwards [small] with lam hl
  intro t₀
  obtain ⟨τ,B,sm,D,atZero,physical,cap,st⟩ := hl t₀
  refine ⟨τ,B,sm,D,atZero,physical,cap,?_⟩
  intro A hA g hg q lower
  let G := materialConnection b hA sm (g ∘ τ) D
  have jointly := hg.comp ((st.comp (contMDiff_fst (J:=axialModel) (N:=AxialPatch b))).prodMk contMDiff_snd)
  have smoothG : MetricFamilySmoothOn D G.metric :=
    materialMetric_family b hA sm D (g ∘ τ) jointly.contMDiffOn
  exact coupled_cometric_with_nonlocal (G:=G) smoothG atZero lower

theorem kummer_product_strip_smooth (P : BackgroundScale) (b : Tip) (h : ℝ) :
    SmoothStripMetric (h:=h) b (fun _ => ambientCapMetric P b) :=
  (ambientCapMetric P b).contMDiff.comp contMDiff_snd

end Ricci5.Kummer.MovingDisk
