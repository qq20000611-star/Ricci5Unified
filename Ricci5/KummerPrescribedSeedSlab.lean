import Ricci5.KummerSeedMetricFamily

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A smooth material Fourier cap on every prescribed closed preterminal slab. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Bundle Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace Ricci5.Kummer.MovingDisk
open RealGeometry CircleHeat DifferentialGeometry Ricci5.Parabolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.Dirichlet DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

theorem seed_prescribed_slab (m : ℕ) :
    ∃ h : ℝ, 0<h ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0, ∀ (t₀ : timeStrip h) (T : ℝ), 0<T → t₀.val+T<0 →
      ∃ (τ : ℝ → timeStrip h) (B : ℝ × Circle → Cut) (sm : SmoothTimeCut B) (D : RealTimeInterval),
        Icc (0:ℝ) T⊆D.regular ∧ (∀ t∈D.carrier, (τ t).val=t₀.val+t) ∧
        (∀ t∈D.carrier, ∀ z, (B (t,z)).val=circleCut m lam (t₀.val+t,z)) ∧
        ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ τ := by
  obtain ⟨h,hh,small⟩ := seed_material_cut m
  refine ⟨h,hh,?_⟩
  filter_upwards [small] with lam hl
  obtain ⟨F,hF,sF⟩ := hl
  intro t₀ T hT hend
  obtain ⟨d,u,hd,su,inside,germ⟩ := Ricci5.Analysis.smooth_slab_time t₀.property.1 hT.le hend
  let τ (t : ℝ) : timeStrip h := ⟨u t,inside t⟩
  have st : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ τ := fun x =>
    (ContMDiffAt.subtypeVal_comp_iff (timeStrip h) τ x).mp (su.contMDiff x)
  let B (p : ℝ × Circle) := F (τ p.1,p.2)
  have sm : SmoothTimeCut B := sF.comp ((st.comp contMDiff_fst).prodMk contMDiff_snd)
  let atZero : (0:ℝ)∈Ioo (-d) (T+d) := ⟨by linarith,by linarith⟩
  let D := RealTimeInterval.openInterval (-d) (T+d) 0 atZero
  have reg : Icc (0:ℝ) T⊆D.regular := fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨τ,B,sm,D,reg,germ,fun t ht z => (hF (τ t,z)).trans
    (congrArg (fun d => circleCut m lam (d,z)) (germ t ht)),st⟩


end Ricci5.Kummer.MovingDisk
