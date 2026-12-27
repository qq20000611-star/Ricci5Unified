import Ricci5.KummerActualMongeSolution
import Ricci5.KummerMongeRicciForm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Positive solutions of the volume equation on every sufficiently small
Kummer scale and vanishing of the coordinate Chern–Ricci form of their
canonical density. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric Forms RadialHodge Variational MetricRigidity
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem exists_monge_with_zero_ricci_form {α : ℝ} (hα : 0<α) (hu : 368*α≤1) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a=R^8 ∧ P.S=R^2 ∧
      ∀ base : Resolved, ∃ v : Resolved → ℝ, v base=0 ∧ PositivePotential P v ∧ PhysicalHolderHessian P α v ∧
        (∀ y (F : SurfaceFrame y), ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val) ∧
        (∀ y, mongeDensity P v 1 y=massConstant P (metricMeasure P)*(P.relativeDensity y)⁻¹) ∧
        ∀ (i : ChartIndex) [Nonempty i.domain] (p : i.domain), i.param p∈i.active P.S →
          ∀ u w : C2, dOne (dc (chartLogDensity P v i)) p.val ![u,w]=0 := by
  obtain ⟨r,hr,solve⟩ := exists_positive_c2_monge_solution hα hu
  obtain ⟨ε,hε,scale⟩ := small_background_scales
  refine ⟨min ε r,lt_min hε hr,fun R hR => ?_⟩
  obtain ⟨P,ha,hS⟩ := scale R ⟨hR.1,(lt_min_iff.mp hR.2).1⟩
  refine ⟨P,ha,hS,fun base => ?_⟩
  obtain ⟨v,h₀,pos,holder,sm,eqn⟩ := solve R ⟨hR.1,(lt_min_iff.mp hR.2).2⟩ P ha hS base
  exact ⟨v,h₀,pos,holder,sm,eqn,chart_ricci_form_zero P sm eqn⟩

end Ricci5.Kummer.RealGeometry
