import Ricci5.KummerMongeHolderSolution
import Ricci5.KummerGlobalWedgeIntegral
import Ricci5.KummerClippedLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The Riemannian measure, compact smooth Poisson inverse and zero
integral of the exact wedge yield an actual positive potential on K3. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric Concentration Forms Variational RadialHodge DifferentialGeometry.Integral.Measure
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem raw_compact_step (P : BackgroundScale) (n : ℕ) (x : Resolved) :
    mongeLinear P (iteratedPotential P (n+1)) x=scalarSeed P (metricMeasure P) x-
      mongeDensity P (iteratedPotential P n) 0 x := by
  change mongeLinear P (nextPotential P (iteratedPotential P n)) x=_
  rw [next_preserves_mass,scalarSeed]; ring

theorem exists_positive_c2_monge_solution {α : ℝ} (hα : 0<α) (hu : 368*α≤1) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ base : Resolved, ∃ v : Resolved → ℝ, v base=0 ∧ PositivePotential P v ∧ PhysicalHolderHessian P α v ∧
        (∀ y (F : SurfaceFrame y), ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val) ∧
        ∀ y, mongeDensity P v 1 y=massConstant P (metricMeasure P)*(P.relativeDensity y)⁻¹ := by
  obtain ⟨r,hr,solve⟩ := normalized_monge_holder_of_iterates hα hu
  refine ⟨r,hr,?_⟩
  intro R hR P ha hS
  let μ := metricMeasure P
  letI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  letI : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  intro base
  refine ⟨normalizedPotential (picardIncrement (fun n => (iteratedPotential P n : Resolved → ℝ))) base,?_⟩
  exact solve R hR P ha hS μ (fun n => (iteratedPotential P n : Resolved → ℝ))
    (fun n => (iteratedPotential P n).contMDiff) rfl (raw_compact_step P) base

theorem clippedNext_eq_raw (P : BackgroundScale) {η : ℝ} (hη : 0<η)
    (f : KummerFunction) (inside : ∀ y, hessianEnergy P f y≤η^2) :
    clippedNext P η f=nextPotential P f := by
  have term (y : Resolved) : clippedFunction P η f y=mongeDensity P f 0 y :=
    clippedDensity_exact P hη f y (inside y)
  have mean : clipMean P η f=0 := by
    unfold clipMean; simp_rw [term]; rw [integral_quadratic_density,zero_div]
  apply (existsUnique_prescribed_linear P (nonlinearDatum P f)).unique _ (next_equation P f)
  refine ⟨(clippedNext_equation P η f).1,?_⟩
  intro y
  change mongeLinear P (clippedNext P η f) y=multiplier P (nonlinearDatum P f)*(P.relativeDensity y)⁻¹-(1+mongeDensity P f 0 y)
  rw [(clippedNext_equation P η f).2,mean,term,scalarSeed,iteration_multiplier_eq_mass]; ring

theorem raw_equals_clipped_on_small_scales {α η : ℝ} (hα : 0<α) (hu : 368*α≤1) (hη : 0<η) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ n, clippedIteration P η n=iteratedPotential P n := by
  obtain ⟨r,_,_,hr,_,_,bound⟩ := picard_positive_energy hα hu hη
  refine ⟨r,hr,?_⟩
  intro R hR P ha hS
  let μ := metricMeasure P
  letI : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  letI : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  have each := bound R hR P ha hS μ (fun k => (iteratedPotential P k : Resolved → ℝ))
    (fun k => (iteratedPotential P k).contMDiff) rfl (raw_compact_step P)
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    change clippedNext P η (clippedIteration P η n)=nextPotential P (iteratedPotential P n)
    rw [ih]; exact clippedNext_eq_raw P hη _ (fun y => (((each n).2 y).2.2).le)

end Ricci5.Kummer.RealGeometry
