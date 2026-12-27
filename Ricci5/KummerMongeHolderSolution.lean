import Ricci5.KummerPositiveMongeSolution

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Hölder regularity of the actual limiting Hessian on an atlas of
marked charts. The scalar determinant and positivity refer to that same limit. -/
noncomputable section
open Set Function Filter Topology Metric MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms RadialHodge

def PhysicalHolderHessian (P : BackgroundScale) (α : ℝ) (v : Resolved → ℝ) : Prop :=
  ∀ y, ∃ (c : LocalPatch) (h : ℝ) (ok : Admissible P h c) (ne : Nonempty (patchIndex c).domain)
    (o : E) (K : ℝ), let e := @realizedChart _ P c h ok ne
    o∈ball (0:E) (h/2) ∧ e o=y ∧ 0≤K ∧ ContDiffOn ℝ 2 (v ∘ e) (ball (0:E) (h/2)) ∧
      ∀ x∈ball (0:E) (h/2), ∀ z∈ball (0:E) (h/2),
        ‖fderiv ℝ (fderiv ℝ (v ∘ e)) x-fderiv ℝ (fderiv ℝ (v ∘ e)) z‖≤K*‖x-z‖^α

private theorem oscillation_tsum {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    {f g : ℕ → V} {C : ℕ → ℝ} {d : ℝ} (sf : Summable f) (sg : Summable g) (sC : Summable C)
    (osc : ∀ n, ‖f n-g n‖≤C n*d) : ‖(∑' n,f n)-(∑' n,g n)‖≤(∑' n,C n)*d := by
  have h : (∑' n,(f n-g n))=(∑' n,f n)-(∑' n,g n) := sf.tsum_sub sg
  exact (congrArg norm h.symm).trans_le (tsum_of_norm_bounded (sC.hasSum.mul_right d) osc)

set_option maxHeartbeats 650000 in
theorem normalized_monge_holder_of_iterates {α : ℝ} (hα : 0<α) (hu : 368*α≤1) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ [MeasurableSpace Resolved] (μ : Measure Resolved) [IsFiniteMeasure μ]
        [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] (u : ℕ → Resolved → ℝ),
        (∀ n, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (u n)) → u 0=(fun _ => 0) →
        (∀ n x, mongeLinear P (u (n+1)) x=scalarSeed P μ x-mongeDensity P (u n) 0 x) →
        ∀ base : Resolved, let v := normalizedPotential (picardIncrement u) base
          v base=0 ∧ PositivePotential P v ∧ PhysicalHolderHessian P α v ∧
          (∀ y (F : SurfaceFrame y), ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val) ∧
          ∀ y, mongeDensity P v 1 y=massConstant P μ*(P.relativeDensity y)⁻¹ := by
  obtain ⟨r,hr,sol⟩ := normalized_monge_solution_of_iterates hα hu
  obtain ⟨s,hs,atlas⟩ := picard_holder_cover hα hu
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro R hR P ha hS _ μ _ _ _ u sm ini eqn base
  obtain ⟨rr,ss⟩ := lt_min_iff.mp hR.2
  obtain ⟨zero,pos,regular,det⟩ := sol R ⟨hR.1,rr⟩ P ha hS μ u sm ini eqn base
  refine ⟨zero,pos,?_,regular,det⟩
  have localCharts := atlas R ⟨hR.1,ss⟩ P ha hS μ u sm ini eqn
  have cover (p) : Nonempty (PotentialSeriesChart (picardIncrement u) p) := by
    obtain ⟨_,_,_,_,D,_,_,_⟩ := localCharts p
    exact ⟨D⟩
  intro y
  obtain ⟨c,h,ok,ne,D,ch,rad,osc⟩ := localCharts y
  let H (n : ℕ) (x : E) := fderiv ℝ (fderiv ℝ (picardIncrement u n ∘ D.chart)) x
  refine ⟨c,h,ok,ne,D.center,∑' n,D.majorant n,?_,?_,?_,?_,?_⟩
  · simpa only [←rad] using D.inner
  · simpa only [←ch] using D.represents
  · exact tsum_nonneg (fun n => (norm_nonneg (H n D.center)).trans (D.second n D.center D.inner))
  · simpa only [←rad,←ch] using (normalizedPotential_chart cover base D).1
  · change ∀ x∈ball (0:E) (h/2), ∀ z∈ball (0:E) (h/2), _
    rw [←ch,←rad]
    intro x hx z hz
    have vx := ((normalizedPotential_chart cover base D).2 x hx).2
    have vz := ((normalizedPotential_chart cover base D).2 z hz).2
    have sums (w) (hw : w∈ball (0:E) D.radius) : Summable (fun n => H n w) := Summable.of_norm_bounded (f:=fun n => H n w) D.summable (fun n => D.second n w hw)
    rw [vx,vz]
    change ‖(∑' n,H n x)-(∑' n,H n z)‖≤_
    exact oscillation_tsum (f:=fun n => H n x) (g:=fun n => H n z) (C:=D.majorant) (d:=‖x-z‖^α)
      (sums x hx) (sums z hz) D.summable (fun n => osc n x hx z hz)

end Ricci5.Kummer.Variational
