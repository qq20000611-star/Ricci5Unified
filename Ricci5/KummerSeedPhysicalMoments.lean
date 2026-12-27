import Ricci5.KummerPhysicalMoments
import Ricci5.KummerCircleDerivative

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The moving Fourier cap with genuine angular differentiation of test
functions and the three fibre moment couplings. All L² and H¹ spaces in
this theorem are those of the compact Kummer reference cap itself. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Function Topology Bundle Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace Ricci5.Kummer.MovingDisk
open RealGeometry CircleHeat DifferentialGeometry Ricci5.Parabolic DifferentialGeometry.Geometry.Curvature

private local instance (b : Tip) (a : Cut) : MeasurableSpace (ConstantCap b a) := borel _
private local instance (b : Tip) (a : Cut) : BorelSpace (ConstantCap b a) := ⟨rfl⟩
private local instance : MeasurableSpace Circle := borel _
private local instance : BorelSpace Circle := ⟨rfl⟩

theorem seed_three_moment_evolution {ι : Type} [Fintype ι] (m : ℕ) (b : Tip) :
    ∃ h : ℝ, 0<h ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0, ∀ t₀ : timeStrip h,
      ∃ (τ : ℝ → timeStrip h) (B : ℝ × Circle → Cut) (sm : SmoothTimeCut B) (D : RealTimeInterval),
        (0:ℝ)∈D.regular ∧ (∀ t∈D.carrier, (τ t).val=t₀.val+t) ∧
        (∀ t∈D.carrier, ∀ z, (B (t,z)).val=circleCut m lam (t₀.val+t,z)) ∧
        ∀ (a : Cut) (g : timeStrip h → SmoothRiemannianMetric axialModel (AxialPatch b)), SmoothStripMetric b g →
          let q := materialMetric b (smoothConstant a) sm (g ∘ τ)
          let projection := basePoint b (fun _ => a) (smoothConstant a)
          let hp : Measurable projection := (basePoint_smooth b _ _).continuous.measurable
          ∀ P A : ι → ι → Fin 3 → Fin 3 → MomentCoefficients (q 0) (baseMap:=projection) D,
            DirichletOperatorEvolution D q (fun i j =>
              (EnergyLower.ofFibreMoments (q 0) hp (angularField b a) (P i j) (A i j)).operator) := by
  obtain ⟨h,hh,good⟩ := seed_nonlocal_evolution (ι:=ι) m b
  refine ⟨h,hh,?_⟩
  filter_upwards [good] with lam caseLam
  intro t₀
  obtain ⟨τ,B,sm,D,atZero,times,radius,solve⟩ := caseLam t₀
  refine ⟨τ,B,sm,D,atZero,times,radius,?_⟩
  intro a g hg q projection hp P A
  exact solve (fun _ => a) (smoothConstant a) g hg (fun i j =>
    EnergyLower.ofFibreMoments (q 0) hp (angularField b a) (P i j) (A i j))

end Ricci5.Kummer.MovingDisk
