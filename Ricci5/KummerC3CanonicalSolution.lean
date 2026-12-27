import Ricci5.KummerCanonicalThirdJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The potential solving the global volume equation has three continuous
derivatives in every holomorphic frame on the compact Kummer surface. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric Forms RadialHodge Variational MetricRigidity
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

theorem exists_positive_c3_monge {α : ℝ} (hα : 0<α) (hu : 368*α≤1) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, ∃ P : BackgroundScale, P.a=R^8 ∧ P.S=R^2 ∧
      ∀ base : Resolved, ∃ v : Resolved → ℝ, v base=0 ∧ PositivePotential P v ∧ PhysicalHolderHessian P α v ∧
        (∀ y (F : SurfaceFrame y), ContDiffAt ℝ 3 (inCoordinates F v) F.parameter.val) ∧
        (∀ y, mongeDensity P v 1 y=massConstant P (metricMeasure P)*(P.relativeDensity y)⁻¹) ∧
        ∀ (i : ChartIndex) [Nonempty i.domain] (p : i.domain), i.param p∈i.active P.S →
          ∀ u w : C2, dOne (dc (chartLogDensity P v i)) p.val ![u,w]=0 := by
  obtain ⟨r,hr,solve⟩ := exists_monge_with_zero_ricci_form hα hu
  refine ⟨r,hr,fun R hR => ?_⟩
  obtain ⟨P,ha,hS,vv⟩ := solve R hR
  refine ⟨P,ha,hS,fun base => ?_⟩
  obtain ⟨v,h₀,pos,holder,sm,eqn,ric⟩ := vv base
  refine ⟨v,h₀,pos,holder,?_,eqn,ric⟩
  intro y F
  let G := P.frame y
  letI : Nonempty G.index.domain := ⟨G.parameter⟩
  have act : G.index.param G.parameter∈G.index.active P.S := by rw [G.at_point]; exact P.frame_active y
  have total := chartTotal_c3 P hα (by linarith) pos holder sm eqn G.index G.parameter act
  have bg := (P.potential_smooth G.index).contDiffAt (x:=G.parameter.val) |>.of_le
    (WithTop.coe_le_coe.mpr (le_top : (3:ℕ∞)≤⊤))
  have vG : ContDiffAt ℝ 3 (inCoordinates G v) G.parameter.val := by
    have hh := total.sub bg
    change ContDiffAt ℝ 3 ((P.potential G.index+inCoordinates G v)-P.potential G.index) _ at hh
    simpa only [add_sub_cancel_left] using hh
  have ht : ContDiffAt ℝ 3 (G.chart ∘ F.chart.symm) F.parameter.val :=
    ((chart_change_hol F G).restrict_scalars ℝ).of_le le_top
  have point := transition_value F G
  rw [←point] at vG
  exact (vG.comp _ ht).congr_of_eventuallyEq (change_coordinates F G v)

end Ricci5.Kummer.RealGeometry
