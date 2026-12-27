import Ricci5.KummerVariableMomentSlab
import Ricci5.KummerSeedScalarFullSlab

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The reference cap is the actual resolved four-dimensional disk times the
circle. Its material pullback carries the prescribed Fourier boundary on the
entire given closed interval before the terminal event. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Bundle Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace Ricci5.Kummer.MovingDisk
open RealGeometry CircleHeat DifferentialGeometry Ricci5.Parabolic DifferentialGeometry.Geometry.Curvature

private local instance (b : Tip) (a : Cut) : MeasurableSpace (ConstantCap b a) := borel _
private local instance (b : Tip) (a : Cut) : BorelSpace (ConstantCap b a) := ⟨rfl⟩
private local instance : MeasurableSpace Circle := borel _
private local instance : BorelSpace Circle := ⟨rfl⟩

theorem seed_material_moment_system {ι : Type} [Fintype ι] (m : ℕ) (b : Tip) :
    ∃ h : ℝ, 0<h ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0, ∀ (t₀ : timeStrip h) (T : ℝ) (ht : 0<T), t₀.val+T<0 →
      ∃ (τ : ℝ → timeStrip h) (B : ℝ × Circle → Cut) (sm : SmoothTimeCut B) (D : RealTimeInterval),
        Icc (0:ℝ) T⊆D.regular ∧ (∀ t∈D.carrier, (τ t).val=t₀.val+t) ∧
        (∀ t∈D.carrier, ∀ z, (B (t,z)).val=circleCut m lam (t₀.val+t,z)) ∧
        ∀ (a : Cut) (g : timeStrip h → SmoothRiemannianMetric axialModel (AxialPatch b)), SmoothStripMetric b g →
          let G := materialConnection b (smoothConstant a) sm (g ∘ τ) D
          let projection := basePoint b (fun _ => a) (smoothConstant a)
          let hp : Measurable projection := (basePoint_smooth b _ _).continuous.measurable
          ∀ P Q : ThreeMomentMatrix (G.metric 0) («π»:=projection) (D:=D) ι,
            MaterialMomentSystem (G.metric 0) hp G (angularField b a) P Q T := by
  obtain ⟨h,hh,good⟩ := seed_prescribed_slab m
  refine ⟨h,hh,?_⟩
  filter_upwards [good] with lam caseLam
  intro t₀ T ht prior
  obtain ⟨τ,B,sm,D,sub,times,radius,st⟩ := caseLam t₀ T ht prior
  refine ⟨τ,B,sm,D,sub,times,radius,?_⟩
  intro a g hg G projection hp P Q
  have jointly := hg.comp ((st.comp (contMDiff_fst (J:=axialModel) (N:=AxialPatch b))).prodMk contMDiff_snd)
  have regular := materialMetric_family b (smoothConstant a) sm D (g ∘ τ) jointly.contMDiffOn
  exact material_moment_system (G.metric 0) hp G (angularField b a) regular ht sub P Q

end Ricci5.Kummer.MovingDisk
